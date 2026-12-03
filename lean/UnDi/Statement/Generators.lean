import UnDi.Statement.Ring

/-!
# The generators `𝒢`

Bian–Selinger, §1 and §3.1. The generators are the one- and two-level matrices of types
`X`, `K` and `i`:
* `X_[j,l]` for `0 ≤ j < l < n`;
* `K_[j,l]` for `0 ≤ j < l < n`;
* `i_[j]`   for `0 ≤ j < n`.
-/

namespace UnDi

noncomputable section

open Matrix

/-- The matrix `X = [[0, 1], [1, 0]]`. -/
def Xmat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The matrix `K = ω†H = 1/(1+i) · [[1, 1], [1, -1]]`. -/
def Kmat : Matrix (Fin 2) (Fin 2) ℂ := (1 + Complex.I)⁻¹ • !![1, 1; 1, -1]

/-- The alphabet of generator symbols `𝒢` for dimension `n`. -/
inductive Gen (n : ℕ) where
  /-- `X_[j,l]`, for `j < l`. -/
  | X (j l : Fin n) (h : j < l)
  /-- `K_[j,l]`, for `j < l`. -/
  | K (j l : Fin n) (h : j < l)
  /-- `i_[j]`. -/
  | i (j : Fin n)
  deriving DecidableEq

/-- The matrix denoted by a generator symbol. -/
def Gen.toMatrix {n : ℕ} : Gen n → Matrix (Fin n) (Fin n) ℂ
  | .X j l _ => twoLevel Xmat j l
  | .K j l _ => twoLevel Kmat j l
  | .i j => oneLevel Complex.I j

/-- The evaluation map `⟦-⟧ : 𝒢* → Mat_n(ℂ)`, sending a word `x₁ ⋯ xₘ` to the matrix product
`⟦x₁⟧ ⋯ ⟦xₘ⟧`. -/
def interp (n : ℕ) : FreeMonoid (Gen n) →* Matrix (Fin n) (Fin n) ℂ :=
  FreeMonoid.lift Gen.toMatrix

/-! One-letter words, for writing relations. -/

namespace Word

variable {n : ℕ}

/-- The one-letter word `X_[j,l]`. -/
abbrev X (j l : Fin n) (h : j < l) : FreeMonoid (Gen n) := FreeMonoid.of (.X j l h)

/-- The one-letter word `K_[j,l]`. -/
abbrev K (j l : Fin n) (h : j < l) : FreeMonoid (Gen n) := FreeMonoid.of (.K j l h)

/-- The one-letter word `i_[j]`. -/
abbrev i (j : Fin n) : FreeMonoid (Gen n) := FreeMonoid.of (.i j)

end Word

end

end UnDi
