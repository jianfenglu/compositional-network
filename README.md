# Lean formalization of trained compositional networks

This project formalizes the main results of Ye Feng and Jianfeng Lu’s *Law of Large Numbers and Central Limit Theorem for Trained Compositional Networks* in Lean 4. The [official arXiv v1 PDF](source/Compositional_Network.pdf) of [arXiv:2612.13817v1](https://arxiv.org/abs/2612.13817v1) is included alongside the matching Lean source.

| Result | Lean entry point |
| --- | --- |
| Continuum well-posedness, Proposition 2.5 | `finite_continuumPathLaw_exists_of_jointPartialBound`, `finite_continuumPathLaw_unique_ae`, and `FiniteContinuumPathLawSolution.depth_profile_estimates_on_support` for (18)–(19) |
| Quantitative trained LLN, Proposition 3.3 and Theorem 3.4 | `trainedCompositionalLLN_of_Assumption22` |
| Trained functional CLT, Theorem 4.5 | `CompositionalNetwork.CLT.nativeTrainedCLT_of_paperAssumptions` (constructs the continuum and native models and gives the same limiting law for the consequences) |
| Loss fluctuations and independent predictions, Corollary 4.6, Remark 4.7 and Corollary 4.8 | `CompositionalNetwork.CLT.nativeTheorem45_terminalConsequences` |

See the [theorem-by-theorem crosswalk](docs/PLAN.md), [trained LLN crosswalk](docs/TRAINED_LLN.md), and [trained CLT crosswalk](docs/CLT_CHECKPOINT.md) for the relation between the paper and the Lean statements.

## Build and verify

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root. The Mathlib cache command is optional but avoids rebuilding Mathlib from source.

```sh
lake exe cache get
lake build CompositionalNetwork CompositionalNetwork.TrainedFunctionalCLTRelease
sha256sum -c source/SHA256SUMS
lake env lean -DautoImplicit=false -DwarningAsError=true TrainedFunctionalCLTReleaseAudit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true PaperCorrespondenceWrappersAudit.lean
```

Lean and mathlib are pinned to v4.28.0, with exact dependency revisions in `lake-manifest.json`. For downstream code, use ordinary imports:

```lean
import CompositionalNetwork
import CompositionalNetwork.TrainedFunctionalCLTRelease

#check CompositionalNetwork.trainedCompositionalLLN_of_Assumption22
#check CompositionalNetwork.CLT.nativeTrainedCLT_of_paperAssumptions
#check CompositionalNetwork.CLT.nativeTheorem45_terminalConsequences
```

## Citation

Please cite Ye Feng and Jianfeng Lu, *Law of Large Numbers and Central Limit Theorem for Trained Compositional Networks*, [arXiv:2612.13817v1](https://arxiv.org/abs/2612.13817v1), 2026. To cite the formalization, include the specific repository release or commit you used.

## Licensing

The Lean source and build files are licensed under the [Apache License, Version 2.0](LICENSE).
The [manuscript PDF](source/Compositional_Network.pdf) is not covered by the code license;
copyright in the manuscript remains with its authors.
