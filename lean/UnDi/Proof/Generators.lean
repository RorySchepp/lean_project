import UnDi.Proof.Soundness

/-!
# The generators lie in `U_n(𝔻[i])`

The easy half of "`𝒢` generates `U_n(𝔻[i])`" (Corollary 2.13, right-to-left): every
generator is unitary with entries in `𝔻[i]`, and `U_n(𝔻[i])` is closed under products,
so every word evaluates to an element of `U_n(𝔻[i])`.
-/

namespace UnDi

open Matrix

variable {n : ℕ}

theorem I_mem_Di : Complex.I ∈ Di := Subring.subset_closure (by simp)

theorem half_mem_Di : (1 / 2 : ℂ) ∈ Di := Subring.subset_closure (by simp)

theorem κ_mem_Di : κ ∈ Di := by
  rw [κ_eq, div_eq_mul_one_div]
  exact Di.mul_mem (Di.sub_mem Di.one_mem I_mem_Di) half_mem_Di

theorem one_mem_U : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ U n :=
  ⟨one_mem _, fun r c => by
    rw [Matrix.one_apply]; split_ifs
    exacts [Di.one_mem, Di.zero_mem]⟩

theorem mul_mem_U {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ U n) (hB : B ∈ U n) :
    A * B ∈ U n :=
  ⟨mul_mem hA.1 hB.1, fun r c => by
    rw [Matrix.mul_apply]
    exact Di.sum_mem fun x _ => Di.mul_mem (hA.2 r x) (hB.2 x c)⟩

/-- `T` is unitary as soon as `T * Tᴴ` acts trivially by left multiplication. -/
theorem mem_unitaryGroup_of_mul_apply {T : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ (M : Matrix (Fin n) (Fin n) ℂ) r c, (T * (Tᴴ * M)) r c = M r c) :
    T ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact eq_of_mul_apply fun M r c => by rw [Matrix.mul_assoc, h, Matrix.one_mul]

theorem Gen.toMatrix_mem_U (g : Gen n) : g.toMatrix ∈ U n := by
  cases g with
  | X j k h =>
    refine ⟨mem_unitaryGroup_of_mul_apply fun M r c => ?_, twoLevel_mem ?_ j k⟩
    · simp only [Gen.toMatrix, twoLevel_conjTranspose _ h.ne, twoLevel_mul_apply _ h.ne]
      split_ifs <;> subst_vars <;> simp_all [Xmat]
    · intro a b; fin_cases a <;> fin_cases b <;> simp [Xmat, Di.one_mem, Di.zero_mem]
  | K j k h =>
    refine ⟨mem_unitaryGroup_of_mul_apply fun M r c => ?_, twoLevel_mem ?_ j k⟩
    · simp only [Gen.toMatrix, twoLevel_conjTranspose _ h.ne, twoLevel_mul_apply _ h.ne]
      split_ifs <;> subst_vars <;> simp_all [Kmat, κ_eq, Complex.ext_iff] <;> ring_nf <;> simp
    · intro a b
      fin_cases a <;> fin_cases b <;> simp [Kmat, κ_mem_Di, Di.neg_mem κ_mem_Di]
  | i j =>
    refine ⟨mem_unitaryGroup_of_mul_apply fun M r c => ?_, oneLevel_mem I_mem_Di j⟩
    simp only [Gen.toMatrix, oneLevel_conjTranspose, oneLevel_mul_apply]
    split_ifs <;> simp_all [← mul_assoc]

/-- Every word evaluates to an element of `U_n(𝔻[i])`. -/
theorem interp_mem_U (w : FreeMonoid (Gen n)) : interp n w ∈ U n := by
  induction w using FreeMonoid.inductionOn with
  | one => simpa using one_mem_U
  | of x => simpa using x.toMatrix_mem_U
  | mul x y hx hy => simpa using mul_mem_U hx hy

end UnDi
