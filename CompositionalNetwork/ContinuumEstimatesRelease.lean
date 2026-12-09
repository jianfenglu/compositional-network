module

public import CompositionalNetwork.ContinuumMarginalSecondMomentAssembly
public import CompositionalNetwork.LLN.ActualContinuumForward

/-!
# Native continuum estimates and auxiliary forward LLN

This facade exposes the finite solution's actual coordinate flow and
its marginal pushforward (12), marginal second moment (13),
characteristic bounds (16), (20), path increment moment (19), and
time estimates (21)–(22). It also exposes the original auxiliary
forward estimate with its expectation inside the time/layer/input
quantifiers. It does not assert joint training comparison or the
functional CLT.
-/
