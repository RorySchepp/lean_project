import UnDi.Proof.Ring

/-!
# Parity in the Gaussian integers

Bian–Selinger, §2.1. We work in Mathlib's `GaussianInt = ℤ[i]`. Let `γ = 1 + i`; it is a
Gaussian prime, `γ ∣ 2` and `2 ∣ γ²` (indeed `γ² = 2i`).

Congruences modulo `γ^k` are written as divisibility `γ ^ k ∣ x - y`. For computations we use
explicit descriptions of divisibility by `γ`, `γ²` and `γ³` in terms of real and imaginary parts
(`γ_dvd_iff`, `γ_sq_dvd_iff`, `γ_cube_dvd_iff`); together these encode the descriptions of
`ℤ[i]/(γ)`, `ℤ[i]/(γ²)` and `ℤ[i]/(γ³)` given in the paper.

* Definition 2.1: `x` is *even* if `γ ∣ x`, otherwise *odd* (`gEven`, `gOdd`).
* Lemma 2.2: `a + b i` is odd iff `a² + b²` is odd (`gOdd_iff_odd_normSq`).
* Lemma 2.3: an odd `x` is congruent to `i^e` modulo `γ³` for some `e ∈ {0,1,2,3}`
  (`gOdd.exists_cong_pow_γ_cube`), and modulo `γ²` for some `e ∈ {0,1}`
  (`gOdd.exists_cong_pow_γ_sq`).
-/

namespace UnDi

/-- `γ = 1 + i ∈ ℤ[i]`. -/
def γ : GaussianInt := ⟨1, 1⟩

/-- `i ∈ ℤ[i]`. -/
def ig : GaussianInt := ⟨0, 1⟩

theorem γ_sq : γ ^ 2 = 2 * ig := by decide

theorem γ_cube : γ ^ 3 = ⟨-2, 2⟩ := by decide

theorem ig_pow_four : ig ^ 4 = 1 := by decide

theorem γ_dvd_two : γ ∣ 2 := ⟨⟨1, -1⟩, by decide⟩

theorem two_dvd_γ_sq : 2 ∣ γ ^ 2 := ⟨ig, γ_sq⟩

theorem γ_ne_zero : γ ≠ 0 := by decide

/-- `γ ∣ a + b i` iff `a + b` is even. -/
theorem γ_dvd_iff (x : GaussianInt) : γ ∣ x ↔ 2 ∣ x.re + x.im := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [γ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    omega
  · intro h
    refine ⟨⟨(x.re + x.im) / 2, (x.im - x.re) / 2⟩, ?_⟩
    ext <;> simp only [γ, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

/-- `γ² ∣ a + b i` iff `a` and `b` are both even. -/
theorem γ_sq_dvd_iff (x : GaussianInt) : γ ^ 2 ∣ x ↔ 2 ∣ x.re ∧ 2 ∣ x.im := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [γ_sq, ig, Zsqrtd.re_mul, Zsqrtd.im_mul]
    norm_num
  · intro h
    refine ⟨⟨x.im / 2, -(x.re / 2)⟩, ?_⟩
    ext <;> simp only [γ_sq, ig, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> norm_num <;> omega

/-- `γ³ ∣ a + b i` iff `4 ∣ a + b` and `4 ∣ b - a`. -/
theorem γ_cube_dvd_iff (x : GaussianInt) :
    γ ^ 3 ∣ x ↔ 4 ∣ x.re + x.im ∧ 4 ∣ x.im - x.re := by
  constructor
  · rintro ⟨y, rfl⟩
    simp only [γ_cube, Zsqrtd.re_mul, Zsqrtd.im_mul]
    omega
  · intro h
    refine ⟨⟨(x.im - x.re) / 4, -((x.re + x.im) / 4)⟩, ?_⟩
    ext <;> simp only [γ_cube, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

/-! ## Definition 2.1 -/

/-- Definition 2.1: a Gaussian integer `x` is *even* if `x ≡ 0 (mod γ)`. -/
def gEven (x : GaussianInt) : Prop := γ ∣ x

/-- Definition 2.1: a Gaussian integer is *odd* if it is not even. -/
def gOdd (x : GaussianInt) : Prop := ¬ gEven x

instance : DecidablePred gEven := fun x => decidable_of_iff _ (γ_dvd_iff x).symm

instance : DecidablePred gOdd := fun x => inferInstanceAs (Decidable (¬ gEven x))

theorem gEven_iff (x : GaussianInt) : gEven x ↔ 2 ∣ x.re + x.im := γ_dvd_iff x

theorem gOdd_iff (x : GaussianInt) : gOdd x ↔ ¬ 2 ∣ x.re + x.im := not_congr (γ_dvd_iff x)

/-- For an integer, being even as a Gaussian integer agrees with being even as an integer. -/
theorem gEven_intCast (n : ℤ) : gEven (n : GaussianInt) ↔ Even n := by
  rw [gEven_iff, even_iff_two_dvd]
  simp

/-! ## Lemma 2.2 -/

/-- Lemma 2.2: `a + b i` is odd iff `‖a + b i‖² = a² + b²` is an odd integer. -/
theorem gOdd_iff_odd_normSq (x : GaussianInt) : gOdd x ↔ Odd (x.re ^ 2 + x.im ^ 2) := by
  rw [gOdd_iff, ← even_iff_two_dvd, ← Int.not_even_iff_odd]
  simp [Int.even_add, parity_simps]

/-! ## Lemma 2.3 -/

theorem ig_pow_zero : ig ^ 0 = ⟨1, 0⟩ := rfl
theorem ig_pow_one : ig ^ 1 = ⟨0, 1⟩ := rfl
theorem ig_pow_two : ig ^ 2 = ⟨-1, 0⟩ := by decide
theorem ig_pow_three : ig ^ 3 = ⟨0, -1⟩ := by decide

/-- Lemma 2.3: if `x` is odd, then `x ≡ ±1, ±i (mod γ³)`, i.e. `x ≡ i^e (mod γ³)` for some
`e ∈ {0, 1, 2, 3}`. -/
theorem gOdd.exists_cong_pow_γ_cube {x : GaussianInt} (hx : gOdd x) :
    ∃ e < 4, γ ^ 3 ∣ x - ig ^ e := by
  rw [gOdd_iff] at hx
  simp only [γ_cube_dvd_iff, Zsqrtd.re_sub, Zsqrtd.im_sub]
  have : (4 ∣ x.re - 1 + x.im ∧ 4 ∣ x.im - (x.re - 1)) ∨
      (4 ∣ x.re + (x.im - 1) ∧ 4 ∣ x.im - 1 - x.re) ∨
      (4 ∣ x.re + 1 + x.im ∧ 4 ∣ x.im - (x.re + 1)) ∨
      (4 ∣ x.re + (x.im + 1) ∧ 4 ∣ x.im + 1 - x.re) := by omega
  rcases this with h | h | h | h
  · exact ⟨0, by norm_num, by simp only [ig_pow_zero]; omega⟩
  · exact ⟨1, by norm_num, by simp only [ig_pow_one]; omega⟩
  · exact ⟨2, by norm_num, by simp only [ig_pow_two]; omega⟩
  · exact ⟨3, by norm_num, by simp only [ig_pow_three]; omega⟩

/-- Lemma 2.3, second part: if `x` is odd, then `x ≡ i^e (mod γ²)` for some `e ∈ {0, 1}`. -/
theorem gOdd.exists_cong_pow_γ_sq {x : GaussianInt} (hx : gOdd x) :
    ∃ e < 2, γ ^ 2 ∣ x - ig ^ e := by
  rw [gOdd_iff] at hx
  simp only [γ_sq_dvd_iff, Zsqrtd.re_sub, Zsqrtd.im_sub]
  by_cases h : 2 ∣ x.re
  · exact ⟨1, by norm_num, by simp only [ig_pow_one]; omega⟩
  · exact ⟨0, by norm_num, by simp only [ig_pow_zero]; omega⟩

end UnDi
