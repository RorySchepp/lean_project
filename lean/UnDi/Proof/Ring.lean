import UnDi.Statement

/-!
# A concrete description of `𝔻[i] = ℤ[1/2, i]`

Bian–Selinger, §2.1: `𝔻[i] = {r + s i | r, s ∈ 𝔻}` where `𝔻 = {a / 2^k | a ∈ ℤ, k ∈ ℕ}`.
Equivalently, `z ∈ 𝔻[i]` if and only if `z = (a + b i) / 2^k` for some `a b : ℤ`, `k : ℕ`
(`mem_Di_iff`).

The proof constructs the subring `dyadicGaussian` of all such numbers, shows that it
contains `1/2` and `i` (so it contains the closure `Di`), and conversely that each
`(a + b i) / 2^k` is built from `i`, integers and `1/2` by ring operations.
-/

namespace UnDi

open Complex

/-- The numbers `(a + b i) / 2^k` with `a b : ℤ` and `k : ℕ`. -/
def IsDyadicGaussian (z : ℂ) : Prop :=
  ∃ (a b : ℤ) (k : ℕ), z = (a + b * I) / 2 ^ k

private theorem two_pow_ne_zero (k : ℕ) : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero

/-- `{(a + b i) / 2^k}` is a subring of `ℂ`. -/
def dyadicGaussian : Subring ℂ where
  carrier := {z | IsDyadicGaussian z}
  zero_mem' := ⟨0, 0, 0, by simp⟩
  one_mem' := ⟨1, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, k, rfl⟩ ⟨c, d, l, rfl⟩
    refine ⟨a * 2 ^ l + c * 2 ^ k, b * 2 ^ l + d * 2 ^ k, k + l, ?_⟩
    rw [div_add_div _ _ (two_pow_ne_zero k) (two_pow_ne_zero l), ← pow_add]
    push_cast
    ring
  neg_mem' := by
    rintro _ ⟨a, b, k, rfl⟩
    exact ⟨-a, -b, k, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, k, rfl⟩ ⟨c, d, l, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c, k + l, ?_⟩
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    push_cast
    linear_combination (b * d : ℂ) * I_sq

theorem mem_dyadicGaussian {z : ℂ} : z ∈ dyadicGaussian ↔ IsDyadicGaussian z := Iff.rfl

theorem I_mem_Di : I ∈ Di := Subring.subset_closure (by simp)

theorem half_mem_Di : (1 / 2 : ℂ) ∈ Di := Subring.subset_closure (by simp)

theorem Di_le_dyadicGaussian : Di ≤ dyadicGaussian := by
  apply Subring.closure_le.mpr
  rintro z (rfl | rfl)
  · exact ⟨1, 0, 1, by simp⟩
  · exact ⟨0, 1, 0, by simp⟩

theorem dyadic_mem_Di (a b : ℤ) (k : ℕ) : ((a : ℂ) + b * I) / 2 ^ k ∈ Di := by
  rw [div_eq_mul_one_div, ← one_div_pow]
  exact Di.mul_mem (Di.add_mem (intCast_mem Di a) (Di.mul_mem (intCast_mem Di b) I_mem_Di))
    (Di.pow_mem half_mem_Di k)

/-- **Concrete description of `𝔻[i]`.** `z ∈ ℤ[1/2, i]` iff `z = (a + b i) / 2^k` for some
integers `a, b` and natural number `k`. -/
theorem mem_Di_iff {z : ℂ} : z ∈ Di ↔ ∃ (a b : ℤ) (k : ℕ), z = (a + b * I) / 2 ^ k := by
  constructor
  · exact fun h => Di_le_dyadicGaussian h
  · rintro ⟨a, b, k, rfl⟩
    exact dyadic_mem_Di a b k

theorem Di_eq_dyadicGaussian : Di = dyadicGaussian :=
  le_antisymm Di_le_dyadicGaussian fun _ h => mem_Di_iff.mpr h

/-- `𝔻[i]` is closed under complex conjugation. -/
theorem star_mem_Di {z : ℂ} (hz : z ∈ Di) : star z ∈ Di := by
  obtain ⟨a, b, k, rfl⟩ := mem_Di_iff.mp hz
  refine mem_Di_iff.mpr ⟨a, -b, k, ?_⟩
  simp

end UnDi
