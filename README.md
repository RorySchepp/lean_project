# Formalization of Bian–Selinger, "Generators and Relations for U_n(Z[1/2, i])"

* `sources/` — the paper (arXiv:2105.14047v2, QPL 2021 / EPTCS 343).
* `lean/` — the Lean 4 + Mathlib development (`cd lean && lake build`).
* `tools/` — helper programs. `tools/install_toolchain.sh` installs Lean and the Mathlib cache.

## Structure of `lean/UnDi`

1. **Background** — empty: the general definitions it would hold are in the Statement file.
2. **Statement** (`UnDi/Statement.lean`) — a single self-contained file with every definition
   needed (monoid presentations, one-/two-level matrices, `𝔻[i]`, `U n`, the generators, the 19
   relations of Figure 1) and `main_result : Prop`.
3. **Proof** (`UnDi/Proof/`) — follows the paper. Not trusted (checked by Lean).
   * `LevelMatrices.lean` — row action of one-/two-level matrices, conjugate transposes.
   * `Ring.lean` — `z ∈ 𝔻[i] ↔ z = (a + b i)/2^k` (`mem_Di_iff`); closure under conjugation. Done.
   * `Parity.lean` — `γ = 1+i`, parity in ℤ[i] (Def. 2.1), Lemmas 2.2 and 2.3. Done.
   * `Lde.lean` — denominator exponents and `lde` for elements, vectors, matrices (Def. 2.4). Done.
   * `Soundness.lean` — all 19 relations of Figure 1 hold; hence `sound` (Remark 3.2). Done.
   * `Generators.lean` — every word evaluates into `U n`. Done.
   * `UnitVector.lean` — unit vectors, Lemma 2.7, Lemma 2.9. Done.
   * `RowOps.lean` — row actions of `K† = K⁷` and `i^q`, Lemma 2.10. Done.
   * `Synthesis.lean` — pivot, level (Def. 2.15), syllables (Cor. 2.8, Lemma 2.10), Algorithm 2.14
     as `normal` (well-founded recursion on the level), Theorem 2.16 (`normal_spec`),
     Lemma 2.12, Corollary 2.13 (`range_interp`). Done.
   * Still to do: completeness (§3, Appendix).
4. **Bridge** (`UnDi/Bridge.lean`) — derives `main_result` from the proof development
   (currently `sorry`). **Main** (`UnDi/Main.lean`) imports only Bridge and proves
   `main_theorem : main_result` in one line.

To trust the result one needs to read only `UnDi/Statement.lean`.
`tools/check_relations.py` numerically checks that the relations of Figure 1 hold (a guard against
transcription errors, not a proof).
