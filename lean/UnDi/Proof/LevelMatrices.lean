import UnDi.Statement

/-!
# Basic facts about one- and two-level matrices

Supporting lemmas for §2.2 of Bian–Selinger. The main tools are the *row action* lemmas
`oneLevel_mul_apply` and `twoLevel_mul_apply`: multiplying a matrix on the left by a one- or
two-level matrix only changes rows `j` (and `k`). Matrix identities between products of level
matrices are proved by multiplying both sides with an arbitrary matrix `M`
(`eq_of_mul_apply`) and comparing entries.
-/

namespace UnDi

open Matrix

section Semiring

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [NonAssocSemiring α]

/-- Two matrices are equal if they act the same way on every matrix by left multiplication. -/
theorem eq_of_mul_apply {A B : Matrix ι ι α} (h : ∀ (M : Matrix ι ι α) r c, (A * M) r c = (B * M) r c) :
    A = B := by
  simpa using Matrix.ext (h 1)

/-- Left multiplication by `z_[j]` scales row `j` by `z`. -/
theorem oneLevel_mul_apply (z : α) (j : ι) (M : Matrix ι ι α) (r c : ι) :
    (oneLevel z j * M) r c = if r = j then z * M j c else M r c := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single r]
  · by_cases h : r = j <;> simp [oneLevel, h]
  · intro x hx
    simp [oneLevel, Ne.symm hx]

/-- Left multiplication by `U_[j,k]` acts by `U` on rows `j, k`. -/
theorem twoLevel_mul_apply (U : Matrix (Fin 2) (Fin 2) α) {j k : ι} (hjk : j ≠ k)
    (M : Matrix ι ι α) (r c : ι) :
    (twoLevel U j k * M) r c =
      if r = j then U 0 0 * M j c + U 0 1 * M k c
      else if r = k then U 1 0 * M j c + U 1 1 * M k c
      else M r c := by
  rw [Matrix.mul_apply]
  by_cases hrj : r = j
  · subst hrj
    rw [Fintype.sum_eq_add r k hjk]
    · simp [twoLevel, Ne.symm hjk]
    · rintro x ⟨h1, h2⟩
      simp [twoLevel, h1, h2, Ne.symm h1]
  by_cases hrk : r = k
  · subst hrk
    rw [Fintype.sum_eq_add j r hjk]
    · simp [twoLevel, hjk, Ne.symm hjk]
    · rintro x ⟨h1, h2⟩
      simp [twoLevel, h1, h2, Ne.symm h2]
  rw [Fintype.sum_eq_single r]
  · simp [twoLevel, hrj, hrk]
  · intro x hx
    simp [twoLevel, hrj, hrk, Ne.symm hx]

end Semiring

end UnDi

namespace UnDi

open Matrix

section Star

variable {ι α : Type*} [DecidableEq ι] [Semiring α] [StarRing α]

theorem oneLevel_conjTranspose (z : α) (j : ι) : (oneLevel z j)ᴴ = oneLevel (star z) j := by
  ext r c
  by_cases h : r = c
  · subst h; by_cases h' : r = j <;> simp [oneLevel, h']
  · simp [oneLevel, h, Ne.symm h]

theorem twoLevel_conjTranspose (U : Matrix (Fin 2) (Fin 2) α) {j k : ι} (hjk : j ≠ k) :
    (twoLevel U j k)ᴴ = twoLevel Uᴴ j k := by
  ext r c
  simp only [conjTranspose_apply, twoLevel, of_apply]
  by_cases hrj : r = j <;> by_cases hrk : r = k <;> by_cases hcj : c = j <;>
    by_cases hck : c = k <;> by_cases hrc : r = c <;> subst_vars <;> simp_all [eq_comm]

end Star

section Subring

variable {ι R : Type*} [DecidableEq ι] [Ring R]

theorem oneLevel_mem {S : Subring R} {z : R} (hz : z ∈ S) (j : ι) (r c : ι) :
    oneLevel z j r c ∈ S := by
  simp only [oneLevel, of_apply]
  split_ifs <;> simp [hz, S.one_mem, S.zero_mem]

theorem twoLevel_mem {S : Subring R} {U : Matrix (Fin 2) (Fin 2) R} (hU : ∀ a b, U a b ∈ S)
    (j k : ι) (r c : ι) : twoLevel U j k r c ∈ S := by
  simp only [twoLevel, of_apply]
  split_ifs <;> simp [hU, S.one_mem, S.zero_mem]

end Subring

end UnDi
