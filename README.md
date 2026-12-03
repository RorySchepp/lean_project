# Formalization of Bian–Selinger, "Generators and Relations for U_n(Z[1/2, i])"

* `sources/` — the paper (arXiv:2105.14047v2, QPL 2021 / EPTCS 343).
* `lean/` — the Lean 4 + Mathlib development (`cd lean && lake build`).
* `tools/` — helper programs. `tools/install_toolchain.sh` installs Lean and the Mathlib cache.

## Structure of `lean/UnDi`

1. **Background** (`UnDi/Background/`) — general definitions not in Mathlib:
   monoid presentations (`IsMonoidPresentation`) and one-/two-level matrices.
2. **Statement** (`UnDi/Statement/`) — the ring `𝔻[i] = ℤ[1/2, i] ⊆ ℂ`, the set `U n`, the
   generators `Gen n` and their interpretation `interp n`, the 19 relations of Figure 1 (`Rel n`),
   and `main_result : Prop`.
3. **Proof** — to come; follows the paper. Not trusted (checked by Lean).
4. **Bridge** (`UnDi/Bridge.lean`) — derives `main_result` from the proof development
   (currently `sorry`). **Main** (`UnDi/Main.lean`) imports only Bridge and proves
   `main_theorem : main_result` in one line.

To trust the result one needs to read only Background and Statement.
`tools/check_relations.py` numerically checks that the relations of Figure 1 hold (a guard against
transcription errors, not a proof).
