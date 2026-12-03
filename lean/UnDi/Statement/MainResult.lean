import UnDi.Statement.Relations

/-!
# Statement of the main result

Bian–Selinger, Theorem 3.1 (Main theorem): for every `n`, the generators `𝒢` together with the
relations `ℛ` of Figure 1 form a presentation of `U_n(𝔻[i])`. That is, the relations are sound
and complete for `U_n(𝔻[i])`, and `𝒢` generates `U_n(𝔻[i])` (Corollary 2.13).
-/

namespace UnDi

/-- **Theorem 3.1.** `(𝒢, ℛ)` is a monoid presentation of `U_n(ℤ[1/2, i])`, for every `n`. -/
def main_result : Prop :=
  ∀ n : ℕ, IsMonoidPresentation (interp n) (U n) (Rel n)

end UnDi
