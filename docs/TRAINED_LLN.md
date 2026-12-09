# Trained compositional law of large numbers

The proof is pinned to the [December 8, 2026 submission manuscript](../source/Compositional_Network.pdf). Import `CompositionalNetwork` for the checked statements.

| Manuscript | Lean result | Verified scope |
| --- | --- | --- |
| Assumptions 2.2–2.3, training equation (5) | `finite_training_family_on` | The exact finite ODE has a jointly continuous solution family, including all initial layer vectors. |
| Appendix B.4, (155)–(161) | `parameterCouplingError_le_inv_depth`, `layerVelocity_continuumVelocity_le_dataRMS`, `parameterCoupling_actual_dataResidual_feedback` | The actual finite gradient and continuum coordinate velocity are compared using the two data square expectations. The outer initialization expectation is justified by dominated differentiation, and the layer average obeys a scalar Grönwall inequality. The deterministic shift of the outgoing adjoint is included. |
| Proposition 3.3, (33) | `trainedParameterCoupling_on_data_support` | The actual finite parameter vector and the canonical characteristic vector use the same label draw from the independent product law. One constant works at all depths and times in the prescribed horizon. |
| Remaining estimates in Proposition 3.3 and Theorem 3.4, (34)–(35) | `trainedCompositionalLLN_on_data_support` | The same original finite/auxiliary pair has the finite-forward estimate and true trained adjoint estimate, and the trained forward comparison at every grid point including the terminal output. Each expectation is inside the time/layer/data quantifiers. |
| Assumptions 2.2–2.3 to the trained LLN | `trainedCompositionalLLN_of_Assumption22` | Uses the literal summed bound on the two first and three second partials, the initial path moment, and the independent product initialization; constructs the actual continuum solution before applying Proposition 3.3 and Theorem 3.4. |

The auxiliary witnesses from Lemmas 3.1 and 3.2 agree with the canonical
continuous characteristic by uniqueness; no second label draw is used.
For the distinct fluctuation-scale limit in Section 4, see the
[trained functional CLT crosswalk](CLT_CHECKPOINT.md).
