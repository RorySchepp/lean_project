import UnDi.Background

/-!
# The ring `𝔻[i] = ℤ[1/2, i]` and the group `U_n(𝔻[i])`

Bian–Selinger, §1 and §2.1, §2.3.
-/

namespace UnDi

noncomputable section

/-- `𝔻[i] = ℤ[1/2, i]`: the smallest subring of `ℂ` containing `1/2` and `i`. -/
def Di : Subring ℂ := Subring.closure {(1 / 2 : ℂ), Complex.I}

/-- `U_n(𝔻[i])`: the unitary `n × n` complex matrices all of whose entries lie in `𝔻[i]`. -/
def U (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | M ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ ∀ r c, M r c ∈ Di}

end

end UnDi
