import Mathlib

/-!
# One- and two-level matrices

Bian–Selinger, Definition 2.5. Rows and columns are indexed by an arbitrary type `ι` with
decidable equality (in the paper, `ι = {0, …, n-1}`).
-/

namespace UnDi

variable {ι α : Type*} [DecidableEq ι] [Zero α] [One α]

/-- The *one-level matrix* `z_[j]`: the identity matrix, except that the entry at `(j, j)`
is `z`. -/
def oneLevel (z : α) (j : ι) : Matrix ι ι α :=
  Matrix.of fun r c => if r = c then (if r = j then z else 1) else 0

/-- The *two-level matrix* `U_[j,k]` of type `U = [[a, b], [c, d]]`: the identity matrix,
except that the entries at `(j,j), (j,k), (k,j), (k,k)` are `a, b, c, d` respectively.
The paper only uses this for `j < k` (in particular `j ≠ k`). -/
def twoLevel (U : Matrix (Fin 2) (Fin 2) α) (j k : ι) : Matrix ι ι α :=
  Matrix.of fun r c =>
    if r = j ∧ c = j then U 0 0
    else if r = j ∧ c = k then U 0 1
    else if r = k ∧ c = j then U 1 0
    else if r = k ∧ c = k then U 1 1
    else if r = c then 1 else 0

end UnDi
