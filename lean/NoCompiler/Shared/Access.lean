import NoCompiler.Shared.Mem

/-!
Layer 1 of `docs/implementation/soundness.md`: memory accesses, for an address width `w`.

An access of `n` bytes at `A` that the checkers accept lies, as integers, inside a range
`[base, base + len)` of the address space (a capability's bytes or the stack frame), with
`base + len ≤ 2^w` (no wrap-around), and is aligned. The lemmas here turn that integer fact into
the machine's: the region `Region.ofInt base len` covers the access, so each byte is in it, and
a permission holding the region allows the access. They are the arithmetic shared by every
ISA's access rule (RV64 `Typed/Sound/Addr.lean`, AArch64 `A64/Sound/Step.lean`,
ARMv7E-M `Armv7em/Sound/Core.lean`).
-/
namespace NoCompiler.Shared

variable {w : Nat}

/-! ## Addresses as numbers, without wrap-around -/

theorem natCast_two_pow (w : Nat) : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by
  rw [Int.natCast_pow]; rfl

/-- `x` lies in `[B, B + n)` exactly when `x − B < n` (no wrap-around: `B + n ≤ 2^w`). -/
theorem sub_lt_iff (x B : BitVec w) (n : Nat) (hB : B.toNat + n ≤ 2 ^ w) :
    (x - B).toNat < n ↔ B.toNat ≤ x.toNat ∧ x.toNat < B.toNat + n := by
  rw [BitVec.toNat_sub]
  have := x.isLt; have := B.isLt
  generalize 2 ^ w = N at *
  by_cases hx : B.toNat ≤ x.toNat
  · have e : (N - B.toNat + x.toNat) % N = x.toNat - B.toNat := by
      rw [show N - B.toNat + x.toNat = (x.toNat - B.toNat) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e]; omega
  · have e : (N - B.toNat + x.toNat) % N = N - B.toNat + x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [e]; omega

theorem toNat_ofInt_of {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ w) :
    ((BitVec.ofInt w a).toNat : Int) = a := by
  have e := natCast_two_pow w
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.emod_eq_of_lt h0 (by omega)]

theorem diff_toNat (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]; have := x.isLt; have := y.isLt
  generalize 2 ^ w = N at *
  rw [show N - y.toNat + x.toNat = (x.toNat - y.toNat) + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Words below a top address: `top − d + o` for `d ≤ top`, `o` small. -/
theorem below_toNat (top : BitVec w) (d o : Nat) (h1 : d ≤ top.toNat)
    (h2 : top.toNat - d + o < 2 ^ w) :
    (top - BitVec.ofNat w d + BitVec.ofNat w o).toNat = top.toNat - d + o := by
  have ht := top.isLt
  have hd : (BitVec.ofNat w d).toNat = d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (top - BitVec.ofNat w d).toNat = top.toNat - d := by
    rw [diff_toNat _ _ (by omega), hd]
  rw [toNat_add_ofNat (by omega), hsub]

/-- `top − d` as a number. -/
theorem sub_ofNat_toNat (top : BitVec w) (d : Nat) (h : d ≤ top.toNat) :
    (top - BitVec.ofNat w d).toNat = top.toNat - d := by
  have := below_toNat top d 0 h (by have := top.isLt; omega)
  simpa using this

/-! ## Regions from integer ranges -/

namespace Region

/-- The region `[base, base + len)`, from integers (a capability's bytes). -/
def ofInt (w : Nat) (base len : Int) : Region w := ⟨BitVec.ofInt w base, len.toNat⟩

/-- The `n` bytes below `top` (a stack frame). -/
def below (top : BitVec w) (n : Nat) : Region w := ⟨top - BitVec.ofNat w n, n⟩

/-- Membership in an integer range inside the address space. -/
theorem ofInt_mem_iff {base len : Int} (h0 : 0 ≤ base) (h1 : 0 ≤ len) (h2 : base + len ≤ 2 ^ w)
    (x : BitVec w) :
    (ofInt w base len).mem x ↔ base ≤ x.toNat ∧ (x.toNat : Int) < base + len := by
  unfold ofInt mem
  simp only
  have e := natCast_two_pow w
  by_cases hl : len = 0
  · rw [hl]; simp only [Int.toNat_zero, Nat.not_lt_zero, false_iff]; omega
  have hb := toNat_ofInt_of (w := w) h0 (by omega)
  rw [sub_lt_iff _ _ _ (by omega)]
  omega

/-- Membership in the `n` bytes below `top`, by numbers. -/
theorem below_mem_iff (top : BitVec w) (n : Nat) (hn : n ≤ top.toNat) (x : BitVec w) :
    (below top n).mem x ↔ top.toNat - n ≤ x.toNat ∧ x.toNat < top.toNat := by
  have hB := sub_ofNat_toNat top n hn
  unfold below mem
  simp only
  rw [sub_lt_iff _ _ _ (by have := top.isLt; omega), hB]
  omega

/-- An access `[A, A + n)` inside the integer range covers its bytes. -/
theorem ofInt_covers {base len : Int} (h0 : 0 ≤ base) (h1 : 0 ≤ len) (h2 : base + len ≤ 2 ^ w)
    {A : BitVec w} {n : Nat} (hlo : base ≤ A.toNat) (hhi : (A.toNat : Int) + n ≤ base + len) :
    (ofInt w base len).covers A n := by
  unfold ofInt covers
  simp only
  have e := natCast_two_pow w
  have hA := A.isLt
  have hb := toNat_ofInt_of (w := w) h0 (by omega)
  rw [diff_toNat _ _ (by omega)]
  omega

/-- An access `[A, A + n)` inside the `k` bytes below `top` is covered by them. -/
theorem below_covers {top A : BitVec w} {k n : Nat} (hk : k ≤ top.toNat)
    (hlo : top.toNat - k ≤ A.toNat) (hhi : A.toNat + n ≤ top.toNat) : (below top k).covers A n := by
  unfold below covers
  simp only
  rw [diff_toNat _ _ (by rw [sub_ofNat_toNat _ _ hk]; exact hlo), sub_ofNat_toNat _ _ hk]
  omega

/-- The bytes `a + i`, `i < n`, of an access a region covers are in the region. -/
theorem covers_mem_add {r : Region w} {a : BitVec w} {n : Nat} (hcov : r.covers a n) :
    ∀ i, i < n → r.mem (a + BitVec.ofNat w i) := by
  intro i hi
  apply covers_mem hcov
  rw [add_ofNat_sub_self, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

end Region

/-! ## Alignment -/

/-- `a` is a multiple of `n` (as an address). -/
def Aligned (a : BitVec w) (n : Nat) : Prop := a.toNat % n = 0

instance (a : BitVec w) (n : Nat) : Decidable (Aligned a n) :=
  inferInstanceAs (Decidable (a.toNat % n = 0))

/-- Alignment from the integer fact the checkers prove. -/
theorem aligned_of_emod {a : BitVec w} {e : Int} {n : Nat} (he : (a.toNat : Int) = e)
    (hd : e % n = 0) : Aligned a n := by
  unfold Aligned
  rw [← he, ← Int.natCast_emod] at hd
  exact_mod_cast hd

theorem aligned_one (a : BitVec w) : Aligned a 1 := Nat.mod_one _

end NoCompiler.Shared
