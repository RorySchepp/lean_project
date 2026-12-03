import UnDi.Proof.UnitVector

/-!
# Row operations

Bian–Selinger, §2.3: row actions of the generators used by the synthesis algorithm, and

* Lemma 2.10 (row operation, `row_operation`): if two entries `v_j`, `v_l` of a vector have
  least denominator exponent `k > 0`, then for some `q ∈ {0, 1}` the operation
  `K†_[j,l] i^q_[l]` lowers the least denominator exponent of both, and changes no other entry.

As in Remark 2.6, the algorithm uses `K† = K⁷` (as a word: `K_[j,l]^7`).
-/

namespace UnDi

open Complex GaussianInt Matrix

variable {n : ℕ}

/-- The scalar `1/(1-i) = (1+i)/2` appearing in `K† = 1/(1-i) · [[1, 1], [1, -1]]`. -/
noncomputable abbrev κbar : ℂ := (1 + I) / 2

/-- Row action of `K†_[j,k] = K_[j,k]^7`. -/
theorem Kdag_mul_apply {j k : Fin n} (h : j < k) (M : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    ((Gen.K j k h).toMatrix ^ 7 * M) r c =
      if r = j then κbar * M j c + κbar * M k c
      else if r = k then κbar * M j c - κbar * M k c else M r c := by
  set T := (Gen.K j k h).toMatrix
  rw [show T ^ 7 * M = T * (T * (T * (T * (T * (T * (T * M)))))) by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]]
  rw [K_K_mul_apply, K_K_mul_apply, K_K_mul_apply, K_mul_apply]
  split_ifs <;> subst_vars <;> simp_all [κ_eq, Complex.ext_iff] <;> ring_nf <;> simp

/-- Row action of `i_[j]^q`. -/
theorem i_pow_mul_apply (j : Fin n) (q : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    ((Gen.i j).toMatrix ^ q * M) r c = if r = j then I ^ q * M j c else M r c := by
  induction q generalizing M with
  | zero => split_ifs with hr <;> simp [hr]
  | succ q ih =>
    rw [pow_succ, Matrix.mul_assoc, ih, i_mul_apply, i_mul_apply]
    split_ifs <;> simp_all [pow_succ, mul_assoc]

/-- The word `K†_[j,l] i^q_[l]` (Lemma 2.10), with `K† = K⁷`. -/
def sylK {j l : Fin n} (h : j < l) (q : ℕ) : FreeMonoid (Gen n) :=
  Word.K j l h ^ 7 * Word.i l ^ q

/-- Row action of the syllable `K†_[j,l] i^q_[l]`. -/
theorem sylK_mul_apply {j l : Fin n} (h : j < l) (q : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (r c : Fin n) :
    (interp n (sylK h q) * M) r c =
      if r = j then κbar * (M j c + I ^ q * M l c)
      else if r = l then κbar * (M j c - I ^ q * M l c) else M r c := by
  simp only [sylK, map_mul, map_pow, interp_of, Matrix.mul_assoc, Kdag_mul_apply,
    i_pow_mul_apply]
  have hjl : j ≠ l := h.ne
  split_ifs <;> subst_vars <;> simp_all <;> ring

/-! ## Lemma 2.10 -/

/-- Key identity: if `γ^{k+1} t = X`, `γ^{k+1} s = Y` and `X + u Y = γ² Z`, then
`γ^k · (t + u s)/(1 - i) = i Z`. -/
theorem kbar_identity {k : ℕ} {t s X Y Z u : ℂ} (hX : X = γc ^ (k + 1) * t)
    (hY : Y = γc ^ (k + 1) * s) (hZ : X + u * Y = γc ^ 2 * Z) :
    I * Z = γc ^ k * (κbar * (t + u * s)) := by
  apply mul_left_cancel₀ γc_ne_zero
  have e : γc * (γc ^ k * (κbar * (t + u * s))) = κbar * (X + u * Y) := by
    rw [hX, hY]; ring
  rw [e, hZ, γc_eq]
  linear_combination (-(1 + I) * Z / 2) * I_sq

/-- If `x` and `y` are odd, then `x ≡ i^q y (mod γ²)` for some `q ∈ {0,1}`; hence both
`x - i^q y` and `x + i^q y` are divisible by `γ²`. -/
theorem exists_q {x y : GaussianInt} (hx : gOdd x) (hy : gOdd y) :
    ∃ q < 2, γ ^ 2 ∣ x - ig ^ q * y ∧ γ ^ 2 ∣ x + ig ^ q * y := by
  obtain ⟨a, ha, hxa⟩ := hx.exists_cong_pow_γ_sq
  obtain ⟨b, hb, hyb⟩ := hy.exists_cong_pow_γ_sq
  simp only [γ_sq_dvd_iff, Zsqrtd.re_sub, Zsqrtd.im_sub] at hxa hyb
  simp only [γ_sq_dvd_iff, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_mul, Zsqrtd.im_mul]
  interval_cases a <;> interval_cases b <;>
    simp only [ig_pow_zero, ig_pow_one] at hxa hyb
  · exact ⟨0, by norm_num, by simp only [ig_pow_zero]; omega⟩
  · exact ⟨1, by norm_num, by simp only [ig_pow_one]; omega⟩
  · exact ⟨1, by norm_num, by simp only [ig_pow_one]; omega⟩
  · exact ⟨0, by norm_num, by simp only [ig_pow_zero]; omega⟩

theorem toComplex_ig : toComplex ig = I := by
  change toComplex ⟨0, 1⟩ = I
  rw [toComplex_def']; simp

/-- **Lemma 2.10, arithmetic core.** If `γ^{k+1} t` and `γ^{k+1} s` are odd, then for some
`q ∈ {0,1}`, `k` is a denominator exponent of both `(t + i^q s)/(1-i)` and `(t - i^q s)/(1-i)`. -/
theorem row_operation_core {k : ℕ} {t s : ℂ} (ht : OddAt (k + 1) t) (hs : OddAt (k + 1) s) :
    ∃ q < 2, IsDenomExp k (κbar * (t + I ^ q * s)) ∧ IsDenomExp k (κbar * (t - I ^ q * s)) := by
  obtain ⟨x, hx, hxo⟩ := ht
  obtain ⟨y, hy, hyo⟩ := hs
  obtain ⟨q, hq, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := exists_q hxo hyo
  refine ⟨q, hq, ⟨ig * z₂, ?_⟩, ⟨ig * z₁, ?_⟩⟩
  · rw [map_mul, toComplex_ig]
    refine kbar_identity hx hy ?_
    have := congrArg toComplex hz₂
    simpa [toComplex_ig] using this
  · rw [map_mul, toComplex_ig, sub_eq_add_neg, ← neg_mul]
    refine kbar_identity hx hy ?_
    have := congrArg toComplex hz₁
    simp only [map_sub, map_mul, map_pow, toComplex_ig] at this
    rw [neg_mul, ← sub_eq_add_neg, this]

end UnDi
