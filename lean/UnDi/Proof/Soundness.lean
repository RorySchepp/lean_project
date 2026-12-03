import UnDi.Proof.LevelMatrices

/-!
# Soundness of the relations (Remark 3.2)

Every relation of Figure 1 holds in `U_n(𝔻[i])`; hence (Remark 2.17) so does every
consequence of the relations.
-/

namespace UnDi

open Matrix

noncomputable section

variable {n : ℕ}

/-- The scalar `1/(1+i)` appearing in `K`. -/
abbrev κ : ℂ := (1 + Complex.I)⁻¹

theorem κ_eq : κ = (1 - Complex.I) / 2 := by
  apply inv_eq_of_mul_eq_one_right
  simp [Complex.ext_iff]
  norm_num

@[simp] theorem interp_of (g : Gen n) : interp n (FreeMonoid.of g) = g.toMatrix :=
  FreeMonoid.lift_eval_of _ _

/-! Row action of the generators. -/

theorem X_mul_apply {j k : Fin n} (h : j < k) (M : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    ((Gen.X j k h).toMatrix * M) r c =
      if r = j then M k c else if r = k then M j c else M r c := by
  simp [Gen.toMatrix, twoLevel_mul_apply _ h.ne, Xmat]

theorem K_mul_apply {j k : Fin n} (h : j < k) (M : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    ((Gen.K j k h).toMatrix * M) r c =
      if r = j then κ * M j c + κ * M k c
      else if r = k then κ * M j c - κ * M k c else M r c := by
  simp [Gen.toMatrix, twoLevel_mul_apply _ h.ne, Kmat, sub_eq_add_neg]

theorem i_mul_apply (j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    ((Gen.i j).toMatrix * M) r c = if r = j then Complex.I * M j c else M r c := by
  simp [Gen.toMatrix, oneLevel_mul_apply]

/-- Rewrites a goal `interp n w = interp n v` into an entrywise statement about the row
action of both sides on an arbitrary matrix `M`, case-splits on the row, and closes the
resulting identities in `ℂ`. -/
macro "level_tac" : tactic => `(tactic| (
  apply eq_of_mul_apply
  intro M r c
  simp only [map_mul, map_pow, map_one, interp_of, pow_succ, pow_zero, one_mul,
    Matrix.mul_assoc, Matrix.one_mul, X_mul_apply, K_mul_apply, i_mul_apply]
  split_ifs <;> subst_vars <;> simp_all [κ_eq, Complex.ext_iff] <;> (try ring_nf) <;> (try simp_all) <;> (try omega)))

/-- `K_[j,k]²` acts as the scalar `-i` on rows `j` and `k`. -/
theorem K_K_mul_apply {j k : Fin n} (h : j < k) (M : Matrix (Fin n) (Fin n) ℂ) (r c : Fin n) :
    ((Gen.K j k h).toMatrix * ((Gen.K j k h).toMatrix * M)) r c =
      if r = j ∨ r = k then -Complex.I * M r c else M r c := by
  simp only [K_mul_apply]
  split_ifs <;> subst_vars <;> simp_all [κ_eq, Complex.ext_iff] <;> ring_nf <;> simp

/-- Relation (3): `K_[j,k]⁸ ∼ ε`. -/
theorem rel3_sound {j k : Fin n} (hjk : j < k) : interp n (Word.K j k hjk ^ 8) = interp n 1 := by
  apply eq_of_mul_apply
  intro M r c
  rw [map_pow, map_one, interp_of]
  simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc, K_K_mul_apply]
  split_ifs <;> simp_all [Complex.ext_iff]

set_option linter.unusedSimpArgs false in
/-- Relation (19): `K_[j,k] K_[l,m] K_[j,l] K_[k,m] ∼ K_[j,l] K_[k,m] K_[j,k] K_[l,m]`. -/
theorem rel19_sound {j k l m : Fin n} (hjk : j < k) (hlm : l < m) (hjl : j < l) (hkm : k < m)
    (hkl : k ≠ l) :
    interp n (Word.K j k hjk * Word.K l m hlm * Word.K j l hjl * Word.K k m hkm) =
      interp n (Word.K j l hjl * Word.K k m hkm * Word.K j k hjk * Word.K l m hlm) := by
  have hjm : j < m := hjl.trans hlm
  have ne := And.intro hjk.ne <| And.intro hjk.ne' <| And.intro hlm.ne <| And.intro hlm.ne' <|
    And.intro hjl.ne <| And.intro hjl.ne' <| And.intro hkm.ne <| And.intro hkm.ne' <|
    And.intro hjm.ne <| And.intro hjm.ne' <| And.intro hkl (Ne.symm hkl)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := ne
  apply eq_of_mul_apply
  intro M r c
  simp only [map_mul, interp_of, Matrix.mul_assoc, K_mul_apply]
  by_cases hr1 : r = j
  · subst hr1; simp [h1, h3, h5, h7, h9, h11, h2, h4, h6, h8, h10, h12]; ring
  by_cases hr2 : r = k
  · subst hr2; simp [h1, h3, h5, h7, h9, h11, h2, h4, h6, h8, h10, h12]; ring
  by_cases hr3 : r = l
  · subst hr3; simp [h1, h3, h5, h7, h9, h11, h2, h4, h6, h8, h10, h12]; ring
  by_cases hr4 : r = m
  · subst hr4; simp [h1, h3, h5, h7, h9, h11, h2, h4, h6, h8, h10, h12]; ring
  simp [hr1, hr2, hr3, hr4]

/-- Each relation of Figure 1 is true. -/
theorem rel_sound {w v : FreeMonoid (Gen n)} (h : Rel n w v) : interp n w = interp n v := by
  cases h
  case r3 j k hjk => exact rel3_sound hjk
  case r19 j k l m hjk hlm hjl hkm hkl => exact rel19_sound hjk hlm hjl hkm hkl
  all_goals level_tac

/-- Soundness: every consequence of the relations is true (Remark 2.17). -/
theorem sound (w v : FreeMonoid (Gen n)) (h : conGen (Rel n) w v) : interp n w = interp n v := by
  have : conGen (Rel n) ≤ Con.ker (interp n) :=
    Con.conGen_le.mpr fun _ _ hr => rel_sound hr
  exact this h

end

end UnDi
