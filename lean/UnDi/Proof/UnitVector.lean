import UnDi.Proof.Lde
import UnDi.Proof.Generators

/-!
# Unit vectors

Bian–Selinger, §2.3, Lemmas 2.7 and 2.9.

A vector `v : ι → ℂ` is a *unit vector* if `‖v‖² = ∑ |v_j|² = 1`. Every column of a unitary
matrix is a unit vector (`unitVec_col`), and distinct columns are orthogonal.

* Lemma 2.7 (`unitVec_gauss`): a unit vector with entries in `ℤ[i]` has exactly one non-zero
  entry, and that entry is a power of `i`.
* Lemma 2.9 (`even_card_oddAt`): if `v ∈ 𝔻[i]^n` is a unit vector with least denominator
  exponent `k > 0`, then `γ^k v` has an even number of odd entries.
-/

namespace UnDi

open Complex GaussianInt Matrix

/-- `v` is a unit vector: `∑ |v_j|² = 1`. -/
def IsUnitVec {ι : Type*} [Fintype ι] (v : ι → ℂ) : Prop := ∑ j, normSq (v j) = 1

/-! ## Columns of unitary matrices -/

section Columns

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}

/-- Inner product of two columns of a unitary matrix. -/
theorem col_inner (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) (c p : Fin n) :
    ∑ r, star (M r c) * M r p = (1 : Matrix (Fin n) (Fin n) ℂ) c p := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hM
  rw [← hM, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply]

/-- Every column of a unitary matrix is a unit vector. -/
theorem unitVec_col (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) (p : Fin n) :
    IsUnitVec fun r => M r p := by
  have h := col_inner hM p p
  simp only [Matrix.one_apply_eq] at h
  unfold IsUnitVec
  apply Complex.ofReal_injective
  push_cast
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

/-- If column `c` of a unitary matrix is the standard basis vector `e_c`, then every other
column `p` has a zero entry in row `c`. -/
theorem entry_eq_zero_of_col_eq (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) {c p : Fin n}
    (hcp : c ≠ p) (hc : ∀ r, M r c = (1 : Matrix (Fin n) (Fin n) ℂ) r c) : M c p = 0 := by
  have h := col_inner hM c p
  rw [Matrix.one_apply_ne hcp, Fintype.sum_eq_single c] at h
  · simpa [hc c] using h
  · intro r hr
    simp [hc r, Matrix.one_apply_ne hr]

end Columns

/-! ## Gaussian integers as complex numbers -/

theorem normSq_toComplex (x : GaussianInt) :
    normSq (toComplex x) = ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) := by
  rw [toComplex_def, normSq_apply]
  simp
  ring

/-- If a complex number is a Gaussian integer, its squared norm is an integer. -/
theorem IsGaussInt.normSq {z : ℂ} (h : IsGaussInt z) :
    ∃ N : ℤ, 0 ≤ N ∧ Complex.normSq z = N := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, by positivity, normSq_toComplex x⟩

/-! ## Lemma 2.7 -/

/-- The Gaussian integers of norm `1` are the powers of `i`. -/
theorem eq_I_pow_of_normSq_eq_one {x : GaussianInt} (h : x.re ^ 2 + x.im ^ 2 = 1) :
    ∃ e < 4, toComplex x = I ^ e := by
  have ha : -1 ≤ x.re ∧ x.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg x.im]
  have hb : -1 ≤ x.im ∧ x.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg x.re]
  rw [toComplex_def]
  obtain ⟨a, b⟩ := x
  simp only at ha hb h ⊢
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at h
  · exact ⟨2, by norm_num, by simp [pow_succ, I_mul_I]⟩
  · exact ⟨3, by norm_num, by simp [pow_succ, I_mul_I]⟩
  · exact ⟨1, by norm_num, by simp⟩
  · exact ⟨0, by norm_num, by simp⟩

/-- **Lemma 2.7.** A unit vector with entries in `ℤ[i]` has exactly one non-zero entry, and that
entry is a power of `i`. -/
theorem unitVec_gauss {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℂ}
    (hv : IsUnitVec v) (hg : ∀ j, IsGaussInt (v j)) :
    ∃ m, (∀ j, j ≠ m → v j = 0) ∧ ∃ e < 4, v m = I ^ e := by
  unfold IsUnitVec at hv
  -- Some entry is non-zero.
  obtain ⟨m, hm⟩ : ∃ m, v m ≠ 0 := by
    by_contra! h
    simp [h] at hv
  obtain ⟨N, hN0, hN⟩ := (hg m).normSq
  have hN1 : (1 : ℝ) ≤ N := by
    have : N ≠ 0 := by
      rintro rfl
      exact hm (Complex.normSq_eq_zero.mp (by simpa using hN))
    exact_mod_cast (show (1 : ℤ) ≤ N by omega)
  -- All other entries vanish.
  have hrest : ∑ j ∈ Finset.univ.erase m, normSq (v j) = 0 := by
    have h := Finset.add_sum_erase Finset.univ (fun j => normSq (v j)) (Finset.mem_univ m)
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase m, normSq (v j) :=
      Finset.sum_nonneg fun j _ => normSq_nonneg _
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => normSq_nonneg _] at hrest
  refine ⟨m, fun j hj => normSq_eq_zero.mp (hrest j (by simp [hj])), ?_⟩
  -- The non-zero entry has norm 1.
  have hm1 : normSq (v m) = 1 := by
    have h := Finset.add_sum_erase Finset.univ (fun j => normSq (v j)) (Finset.mem_univ m)
    rw [Finset.sum_eq_zero hrest, hv] at h
    simpa using h
  obtain ⟨x, hx⟩ := hg m
  rw [← hx, normSq_toComplex] at hm1
  rw [← hx]
  exact eq_I_pow_of_normSq_eq_one (by exact_mod_cast hm1)

/-! ## Lemma 2.9 -/

/-- `γ^k t` is an odd Gaussian integer. -/
def OddAt (k : ℕ) (t : ℂ) : Prop := ∃ x : GaussianInt, toComplex x = γc ^ k * t ∧ gOdd x

theorem oddAt_iff_of_eq {k : ℕ} {t : ℂ} {x : GaussianInt} (hx : toComplex x = γc ^ k * t) :
    OddAt k t ↔ gOdd x := by
  constructor
  · rintro ⟨y, hy, hodd⟩
    rwa [toComplex_injective (hy.trans hx.symm)] at hodd
  · exact fun h => ⟨x, hx, h⟩

/-- For `k > 0` and `k` a denominator exponent of `t`, `γ^k t` is odd iff `lde t = k`. -/
theorem oddAt_iff_lde_eq {k : ℕ} {t : ℂ} (ht : t ∈ Di) (hk : 0 < k) (htk : IsDenomExp k t) :
    OddAt k t ↔ lde t = k := by
  obtain ⟨x, hx⟩ := htk
  rw [oddAt_iff_of_eq hx]
  constructor
  · intro hodd
    refine le_antisymm (lde_le ⟨x, hx⟩) ?_
    by_contra! hlt
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hk
    obtain ⟨y, hy⟩ := (lde_spec ht).mono (show lde t ≤ k' by omega)
    apply hodd
    refine ⟨y, toComplex_injective ?_⟩
    rw [map_mul, hy, hx, pow_succ]
    ring
  · rintro rfl
    exact gOdd_of_lde_pos hk hx

theorem normSq_γc : normSq γc = 2 := by
  rw [γc_eq, normSq_apply]; norm_num

open Classical in
/-- **Lemma 2.9.** If `v ∈ 𝔻[i]^n` is a unit vector with least denominator exponent `k > 0`,
then `γ^k v` has an even number of odd entries. -/
theorem even_card_oddAt {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v)
    (hD : ∀ j, v j ∈ Di) (hk : 0 < ldeFam v) :
    Even (Finset.univ.filter fun j => OddAt (ldeFam v) (v j)).card := by
  classical
  set k := ldeFam v
  have hspec := ldeFam_spec hD
  choose x hx using hspec
  -- `∑ ‖w_j‖² = 2^k`
  have hsum : ∑ j, ((x j).re ^ 2 + (x j).im ^ 2) = (2 : ℤ) ^ k := by
    have h : ∑ j, normSq (toComplex (x j)) = 2 ^ k := by
      simp_rw [hx, normSq_mul, map_pow, normSq_γc, ← Finset.mul_sum]
      rw [show ∑ j, normSq (v j) = 1 from hv, mul_one]
    simp_rw [normSq_toComplex] at h
    exact_mod_cast h
  have hodd : ∀ j, OddAt k (v j) ↔ Odd ((x j).re ^ 2 + (x j).im ^ 2) := fun j => by
    rw [oddAt_iff_of_eq (hx j), gOdd_iff_odd_normSq]
  -- reduce modulo 2
  have hmod : (∑ j, ((x j).re ^ 2 + (x j).im ^ 2)) % 2 =
      (∑ j, ((x j).re ^ 2 + (x j).im ^ 2) % 2) % 2 := Finset.sum_int_mod _ _ _
  have hterm : ∀ j, ((x j).re ^ 2 + (x j).im ^ 2) % 2 =
      if OddAt k (v j) then 1 else 0 := fun j => by
    rw [hodd j, Int.odd_iff]
    rcases Int.emod_two_eq_zero_or_one ((x j).re ^ 2 + (x j).im ^ 2) with h | h <;> simp [h]
  simp_rw [hterm, Finset.sum_boole, hsum] at hmod
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_lt hk
  rw [show (2 : ℤ) ^ k = 2 ^ k' * 2 by rw [hk', zero_add, pow_succ], Int.mul_emod_left] at hmod
  rw [Nat.even_iff]
  omega

end UnDi
