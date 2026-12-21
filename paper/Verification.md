# Checking the journal manuscript

[The paper](Schesler.pdf) and [LaTeX source](Schesler.tex) use the Lean files at [4e662f8a98ccce839cf1341702f70bb2687047d8](https://github.com/TaifengYi/Schesler-Problem/commit/4e662f8a98ccce839cf1341702f70bb2687047d8). A full archive contains the sources and logs, so no repository access is needed to inspect it. Run the [reproduction commands](../VERIFICATION.md) from the repository root. To typeset the paper, run pdfLaTeX twice in this directory with the AMS, Latin Modern, TikZ, microtype, bookmark and booktabs packages installed.

The correspondence table is in Appendix A. Appendix B describes the models used for the standard comparison results. Appendix C gives verification instructions and the AI disclosure.

[Paper.lean](../Paper.lean) imports Geometry. Its namespace is `Schesler.Paper`.

| Manuscript | Companion results |
| --- | --- |
| Theorem 1, including zero in the character space | `coordinates`, `coordinates_apply` |
| Equation (1) on all positive rays | `sigma_formula` |
| Equation (2) for every lattice subgroup | `below_q`, `preimage_formula` |
| Primitive kernels | `primitive_kernel` |
| Corollary 2 on the same group | `three_answers` |
| Figures 2 and 3 | `triangle_check`, `three_arrows` |
| Proposition 8 for the intermediate group | `clique_formula` |

The figure check constructs the three ordered vertices with cut zero, verifies closure and the colour sum, and computes the transformation of labels from (2, −1, 4) to (0, 0, 5). The kernel statement for (2, −1) is a separate theorem. See [the ten axiom reports](CompanionAudit.txt) and [replay including the companion](CompanionReplay.txt). All Lean statements and the proof logs can be inspected separately from the historical discussion and exposition.
