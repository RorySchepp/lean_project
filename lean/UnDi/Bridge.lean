import UnDi.Statement

/-!
# Bridge

Connects the (untrusted) proof development to the trusted statement: this file will import
the proof files and derive `main_result` from the results proved there, translating between
the proof's internal representations and the definitions in `UnDi.Statement`.

`UnDi.Main` imports only this file.
-/

namespace UnDi

/-- Theorem 3.1, in exactly the form of `main_result`. -/
theorem main_result_of_bridge : main_result := by
  sorry -- to be derived from the proof development

end UnDi
