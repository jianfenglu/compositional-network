# Manuscript crosswalk

The [submitted manuscript](../source/Compositional_Network.pdf) is the December 8, 2026 author copy by Ye Feng and Jianfeng Lu (79 pages, 684,397 bytes). Its page text, theorem statements, equation numbering, and pagination match the submission preview after omitting the temporary submission stamp. Verify the exact PDF with `sha256sum -c source/SHA256SUMS`.

| Location | Submission correspondence |
| --- | --- |
| §2.2 and Proposition 2.5 | The new display (12) is a linear-growth bound derived from Assumption 2.2(ii), not a new hypothesis. The coordinate characteristic equation is (13), its depth/label Lipschitz bound is (17), the support-point forward/adjoint depth bounds are (18)–(19), the path-law depth moment is (20), and the time estimates are (21)–(23). |
| Appendix A.1 | The prescribed-profile estimate (88) and its fixed-point use (106) keep their labels. |
| §3 and Appendix B | Proposition 3.3 uses (33) and Theorem 3.4 uses (34)–(35). The comparison uses the same original initialization and auxiliary characteristics. Appendix B.2 uses (130)–(132) for the deterministic estimates and (133)–(135) for the support bounds; Appendix B.4 uses (155)–(161) for the trained-parameter proof. |
| §4 and Appendix C | The sampling covariance is (42), the linear fluctuation system is (48), the joint CLT and terminal prediction are (52)–(53), and independent-run variability is (54)–(55). Lemma 4.4 and the named theorems and consequences keep their labels. Appendix C.1–C.2 uses (162)–(188); in C.12 the sampled adjoint expansion is (267), its Taylor remainder bound is (268), and the backward state-sum identity is (269). |

The main hypotheses, trained comparisons, limiting law and readouts of the checked Lean statements do not change. See the [formalization plan](PLAN.md), [LLN crosswalk](TRAINED_LLN.md), and [CLT crosswalk](CLT_CHECKPOINT.md).
