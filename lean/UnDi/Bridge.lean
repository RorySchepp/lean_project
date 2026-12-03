import UnDi.Statement
import UnDi.Proof.Soundness
import UnDi.Proof.Generators

/-!
# Bridge

Connects the (untrusted) proof development to the trusted statement: this file imports
the proof files and derives `main_result` from the results proved there.

`UnDi.Main` imports only this file.

Status:
* soundness (`sound`) — proved;
* every word evaluates into `U_n(𝔻[i])` (`interp_mem_U`) — proved;
* every element of `U_n(𝔻[i])` is the value of a word (Corollary 2.13) — TODO;
* completeness (Lemmas 3.5–3.7 and the Appendix) — TODO.
-/

namespace UnDi

/-- Theorem 3.1, in exactly the form of `main_result`. -/
theorem main_result_of_bridge : main_result := by
  intro n
  refine ⟨?_, sound, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨w, rfl⟩
      exact interp_mem_U w
    · sorry -- Corollary 2.13: exact synthesis
  · sorry -- completeness

end UnDi
