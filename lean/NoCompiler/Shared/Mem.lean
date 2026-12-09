/-!
Layer 1 of `docs/implementation/soundness.md`: memory primitives shared by the ISAs, for an
address width `w` (64 for RV64 and AArch64, 32 for ARMv7E-M).

* regions, permissions and code domains (`Region w`, `Perm w`, `Dom w`), with their lemmas;
* little-endian memory on `BitVec w → Byte` (`readLE`, `writeLE`), with the frame lemmas a
  load after a store needs.

The ISAs keep their names (`NoCompiler.Region`, `Armv7em.Perm32`, …) as abbreviations of these.
-/
namespace NoCompiler.Shared

abbrev Byte := BitVec 8

/-! ## Arithmetic on addresses -/

/-- An aligned access of `n` bytes fits if `n` divides the address-space size. -/
theorem aligned_noWrap {w n : Nat} {a : BitVec w}
    (hd : n ∣ 2 ^ w) (ha : a.toNat % n = 0) : a.toNat + n ≤ 2 ^ w := by
  have hlt := a.isLt
  have hgap := Nat.dvd_sub hd (Nat.dvd_of_mod_eq_zero ha)
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hgap
  omega

/-- Adding an in-range address offset agrees with ordinary addition. -/
theorem toNat_add_ofNat {w : Nat} {A : BitVec w} {i : Nat} (h : A.toNat + i < 2 ^ w) :
    (A + BitVec.ofNat w i).toNat = A.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- `a + k ≠ a` for `0 < k < 2^w`. -/
theorem add_ofNat_ne_self {w : Nat} (a : BitVec w) {k : Nat} (h0 : 0 < k) (hk : k < 2 ^ w) :
    a + BitVec.ofNat w k ≠ a := by
  intro h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at e
  have ha := a.isLt
  generalize 2 ^ w = N at *
  rcases Nat.lt_or_ge (a.toNat + k) N with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at e; omega
  · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at e; omega

/-- `x - z = (x - y) + (y - z)`. -/
theorem sub_eq_sub_add_sub {w : Nat} (x y z : BitVec w) : x - z = (x - y) + (y - z) := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.sub_add_cancel]

/-- `(a + 1) + i = a + (i + 1)`. -/
theorem add_one_add_ofNat {w : Nat} (a : BitVec w) (i : Nat) :
    a + (1 : BitVec w) + BitVec.ofNat w i = a + BitVec.ofNat w (1 + i) := by
  show a + BitVec.ofNat w 1 + _ = _
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  rw [Nat.mod_add_mod]

/-! ## Regions, permissions, code domains -/

/-- `size` bytes from `base`, wrapping at `2^w`. -/
structure Region (w : Nat) where
  base : BitVec w
  size : Nat
  deriving DecidableEq, Repr

namespace Region
variable {w : Nat}
def mem (r : Region w) (x : BitVec w) : Prop := (x - r.base).toNat < r.size
/-- The `n` bytes from `a` all lie in `r`. -/
def covers (r : Region w) (a : BitVec w) (n : Nat) : Prop := (a - r.base).toNat + n ≤ r.size
end Region

structure Perm (w : Nat) where
  /-- Readable only. -/
  rd : List (Region w)
  /-- Readable and writable. -/
  wr : List (Region w)

namespace Perm
variable {w : Nat}
/-- The byte at `x` may be read. -/
def readable (P : Perm w) (x : BitVec w) : Prop := ∃ r ∈ P.rd ++ P.wr, r.mem x
/-- The byte at `x` may be written. -/
def writable (P : Perm w) (x : BitVec w) : Prop := ∃ r ∈ P.wr, r.mem x

/-- Every byte of the `n` bytes from `a` may be read (each byte on its own; the bytes need not
    lie in one region). -/
def canRead (P : Perm w) (a : BitVec w) (n : Nat) : Prop :=
  ∀ i, i < n → P.readable (a + BitVec.ofNat w i)
/-- Every byte of the `n` bytes from `a` may be written. -/
def canWrite (P : Perm w) (a : BitVec w) (n : Nat) : Prop :=
  ∀ i, i < n → P.writable (a + BitVec.ofNat w i)

/-- `P` allows no more than `Q`, byte by byte. -/
structure le (P Q : Perm w) : Prop where
  read : ∀ x, P.readable x → Q.readable x
  write : ∀ x, P.writable x → Q.writable x

theorem le_refl (P : Perm w) : P.le P := ⟨fun _ h => h, fun _ h => h⟩

theorem le_trans {P Q R : Perm w} (h1 : P.le Q) (h2 : Q.le R) : P.le R :=
  ⟨fun x h => h2.read x (h1.read x h), fun x h => h2.write x (h1.write x h)⟩

theorem readable_of_writable {P : Perm w} {x : BitVec w} (h : P.writable x) : P.readable x := by
  obtain ⟨r, hr, hm⟩ := h
  exact ⟨r, List.mem_append.2 (.inr hr), hm⟩

theorem canRead_of_canWrite {P : Perm w} {a : BitVec w} {n : Nat} (h : P.canWrite a n) :
    P.canRead a n := fun i hi => readable_of_writable (h i hi)

theorem canRead_mono {P Q : Perm w} (h : P.le Q) {a : BitVec w} {n : Nat} (hc : P.canRead a n) :
    Q.canRead a n := fun i hi => h.read _ (hc i hi)

theorem canWrite_mono {P Q : Perm w} (h : P.le Q) {a : BitVec w} {n : Nat}
    (hc : P.canWrite a n) : Q.canWrite a n := fun i hi => h.write _ (hc i hi)

theorem canRead_zero (P : Perm w) (a : BitVec w) : P.canRead a 0 := fun _ h => absurd h (by omega)
theorem canWrite_zero (P : Perm w) (a : BitVec w) : P.canWrite a 0 :=
  fun _ h => absurd h (by omega)

/-- Everything. -/
def top (w : Nat) : Perm w := { rd := [], wr := [⟨0#w, 2 ^ w⟩] }

theorem top_writable (x : BitVec w) : (top w).writable x :=
  ⟨⟨0#w, 2 ^ w⟩, by simp [top], by simpa [Region.mem] using x.isLt⟩

theorem top_readable (x : BitVec w) : (top w).readable x :=
  readable_of_writable (top_writable x)

theorem top_canRead (a : BitVec w) (n : Nat) : (top w).canRead a n := fun _ _ => top_readable _
theorem top_canWrite (a : BitVec w) (n : Nat) : (top w).canWrite a n := fun _ _ => top_writable _
end Perm

/-- A code domain: a list of `[base, base + size)` ranges. Decidable, so membership of a
    concrete address is settled by `decide`. -/
abbrev Dom (w : Nat) := List (BitVec w × Nat)

namespace Dom
variable {w : Nat}
def mem (D : Dom w) (x : BitVec w) : Prop := D.any (fun r => decide ((x - r.1).toNat < r.2)) = true

instance (D : Dom w) (x : BitVec w) : Decidable (D.mem x) := inferInstanceAs (Decidable (_ = _))

def sub (D E : Dom w) : Prop := ∀ x, D.mem x → E.mem x

theorem sub_refl (D : Dom w) : D.sub D := fun _ h => h
end Dom

namespace Region
variable {w : Nat}

/-- The bytes `a + i`, `i < n`, of an access covered by `r` are bytes of `r`. -/
theorem covers_mem {r : Region w} {a x : BitVec w} {n : Nat} (hc : r.covers a n)
    (hx : (x - a).toNat < n) : r.mem x := by
  unfold covers at hc; unfold mem
  have e : x - r.base = (x - a) + (a - r.base) := by exact sub_eq_sub_add_sub _ _ _
  rw [e, BitVec.toNat_add]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- `r` lies inside `r'`. -/
def within (r r' : Region w) : Prop := (r.base - r'.base).toNat + r.size ≤ r'.size

theorem covers_of_within {r r' : Region w} {a : BitVec w} {n : Nat} (h : r.covers a n)
    (hw : r.within r') : r'.covers a n := by
  unfold covers within at *
  rw [sub_eq_sub_add_sub a r.base r'.base, BitVec.toNat_add]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) n) (by omega)

theorem within_refl (r : Region w) : r.within r := by simp [within]

theorem mem_of_within {r r' : Region w} {x : BitVec w} (h : r.mem x) (hw : r.within r') :
    r'.mem x := by
  have hc : r.covers x 1 := by unfold covers; unfold mem at h; omega
  have := covers_of_within hc hw
  unfold covers at this; unfold mem; omega
end Region

/-- The bytes `a + i`, `i < n`, are the words `x` with `(x - a).toNat < n`. -/
theorem add_ofNat_sub {w : Nat} (a x : BitVec w) : a + BitVec.ofNat w (x - a).toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem add_ofNat_sub_self {w : Nat} (a : BitVec w) (i : Nat) :
    a + BitVec.ofNat w i - a = BitVec.ofNat w i := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

namespace Perm
variable {w : Nat}

/-- A byte the permission does not let one write is not among the bytes a permitted write of
    `n` bytes from `a` changes. -/
theorem canWrite_far {P : Perm w} {a x : BitVec w} {n : Nat} (hc : P.canWrite a n)
    (hx : ¬ P.writable x) : n ≤ (x - a).toNat :=
  Nat.le_of_not_lt fun hlt => hx (by have := hc _ hlt; rwa [add_ofNat_sub] at this)

/-- The one-region form of the permission judgment: `n` bytes inside one readable region. -/
theorem canRead_of_covers {P : Perm w} {r : Region w} {a : BitVec w} {n : Nat}
    (hr : r ∈ P.rd ++ P.wr) (hc : r.covers a n) : P.canRead a n := by
  intro i hi
  refine ⟨r, hr, Region.covers_mem hc ?_⟩
  rw [add_ofNat_sub_self, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem canWrite_of_covers {P : Perm w} {r : Region w} {a : BitVec w} {n : Nat}
    (hr : r ∈ P.wr) (hc : r.covers a n) : P.canWrite a n := by
  intro i hi
  refine ⟨r, hr, Region.covers_mem hc ?_⟩
  rw [add_ofNat_sub_self, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- `P ≤ Q` from region containment, the form calls need. -/
theorem le_of {P Q : Perm w}
    (hr : ∀ r ∈ P.rd, ∃ r' ∈ Q.rd ++ Q.wr, r.within r')
    (hw : ∀ r ∈ P.wr, ∃ r' ∈ Q.wr, r.within r') : P.le Q := by
  constructor
  · rintro x ⟨r, hr', hm⟩
    rcases List.mem_append.1 hr' with h | h
    · obtain ⟨r', h', hw'⟩ := hr r h; exact ⟨r', h', Region.mem_of_within hm hw'⟩
    · obtain ⟨r', h', hw'⟩ := hw r h
      exact ⟨r', List.mem_append.2 (.inr h'), Region.mem_of_within hm hw'⟩
  · rintro x ⟨r, hr', hm⟩
    obtain ⟨r', h', hw'⟩ := hw r hr'; exact ⟨r', h', Region.mem_of_within hm hw'⟩

theorem le_top (P : Perm w) : P.le (top w) :=
  ⟨fun x _ => top_readable x, fun x _ => top_writable x⟩
end Perm

namespace Dom
variable {w : Nat}
/-- Every range of `D` is one of `E`'s: decidable, so `by decide` settles it for concrete
    domains. -/
theorem sub_of_ranges {D E : Dom w} (h : D.all (fun r => E.contains r) = true) : D.sub E := by
  intro x hx
  unfold mem at *
  obtain ⟨r, hr, hx⟩ := List.any_eq_true.1 hx
  exact List.any_eq_true.2 ⟨r, List.elem_iff.1 (List.all_eq_true.1 h r hr), hx⟩
end Dom

/-! ## Little-endian memory -/

section LE
variable {w : Nat}

/-- `n` bytes from `a` as a natural number, least significant byte first. -/
def readLE (m : BitVec w → Byte) (a : BitVec w) : Nat → Nat
  | 0 => 0
  | n + 1 => (m a).toNat + 256 * readLE m (a + (1 : BitVec w)) n

/-- Store the low `n` bytes of `v` at `a`. -/
def writeLE (m : BitVec w → Byte) (a : BitVec w) (v : Nat) : Nat → (BitVec w → Byte)
  | 0 => m
  | n + 1 =>
    let m' := writeLE m (a + (1 : BitVec w)) (v / 256) n
    fun x => if x = a then BitVec.ofNat 8 v else m' x

/-- `readLE` sees only the `n` bytes from `a`. -/
theorem readLE_congr {m m' : BitVec w → Byte} :
    ∀ {a : BitVec w} {n : Nat}, (∀ i < n, m (a + BitVec.ofNat w i) = m' (a + BitVec.ofNat w i)) →
      readLE m a n = readLE m' a n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    have h0 : m a = m' a := by simpa using h 0 (Nat.zero_lt_succ n)
    have hr : readLE m (a + (1 : BitVec w)) n = readLE m' (a + (1 : BitVec w)) n :=
      readLE_congr fun i hi => by
        have := h (1 + i) (by omega)
        rwa [← add_one_add_ofNat] at this
    simp only [readLE, h0, hr]

/-- A store of `n` bytes at `a` leaves `x` alone when `x` is at least `n` bytes past `a`. -/
theorem writeLE_other (m : BitVec w → Byte) (a : BitVec w) (v : Nat) :
    ∀ n x, n ≤ (x - a).toNat → writeLE m a v n x = m x
  | 0, _, _ => rfl
  | n + 1, x, h => by
    have hne : x ≠ a := by
      intro heq; subst heq; simp at h
    have hlt : n ≤ (x - (a + (1 : BitVec w))).toNat := by
      have hsub : x - (a + (1 : BitVec w)) = (x - a) - (1 : BitVec w) := by
        rw [BitVec.sub_sub]
      rw [hsub, BitVec.toNat_sub]
      have hpos : 0 < (x - a).toNat := by
        have : x - a ≠ 0#w := fun e => hne (by
          have h2 := BitVec.sub_add_cancel x a
          rw [e, BitVec.zero_add] at h2; exact h2.symm)
        exact Nat.pos_of_ne_zero fun z => this (BitVec.eq_of_toNat_eq (by simpa using z))
      have hxa := (x - a).isLt
      have h1 : (1 : BitVec w).toNat = 1 := by
        show (BitVec.ofNat w 1).toNat = 1
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [h1]
      generalize 2 ^ w = N at *
      rw [show N - 1 + (x - a).toNat = (x - a).toNat - 1 + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [writeLE, hne, ite_false]
    exact writeLE_other m (a + (1 : BitVec w)) (v / 256) n x hlt

theorem mod_pow_succ_256 (v n : Nat) :
    v % 256 + 256 * (v / 256 % 256 ^ n) = v % 256 ^ (n + 1) := by
  rw [Nat.pow_succ', Nat.mod_mul]

/-- Reading back the `n` bytes just stored (`n ≤ 2^w`: the bytes do not wrap onto each other). -/
theorem readLE_writeLE_same (m : BitVec w → Byte) (a : BitVec w) (v : Nat) {n : Nat}
    (hn : n ≤ 2 ^ w) : readLE (writeLE m a v n) a n = v % 256 ^ n := by
  induction n generalizing a v with
  | zero => simp [readLE, Nat.mod_one]
  | succ n ih =>
    simp only [readLE, writeLE, ite_true]
    have hc : readLE (fun x => if x = a then BitVec.ofNat 8 v
          else writeLE m (a + (1 : BitVec w)) (v / 256) n x) (a + (1 : BitVec w)) n =
        readLE (writeLE m (a + (1 : BitVec w)) (v / 256) n) (a + (1 : BitVec w)) n := by
      apply readLE_congr
      intro k hk
      rw [add_one_add_ofNat]
      have : a + BitVec.ofNat w (1 + k) ≠ a := add_ofNat_ne_self a (by omega) (by omega)
      simp only [this, ite_false]
    rw [hc, ih _ _ (by omega), BitVec.toNat_ofNat]
    exact mod_pow_succ_256 v n

/-- `n` bytes are less than `256^n`. -/
theorem readLE_lt (m : BitVec w → Byte) (a : BitVec w) : ∀ n, readLE m a n < 256 ^ n
  | 0 => by simp [readLE]
  | n + 1 => by
    have := readLE_lt m (a + 1) n
    have := (m a).isLt
    simp only [readLE, Nat.pow_succ]; omega

/-- A pointer advanced by `n` from `a + m`. -/
theorem add_ofNat_add (a : BitVec w) (m n : Nat) :
    a + BitVec.ofNat w m + BitVec.ofNat w n = a + BitVec.ofNat w (m + n) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

end LE

end NoCompiler.Shared
