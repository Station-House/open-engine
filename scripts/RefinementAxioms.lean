import Refinement
/-! Axioms of the refinement theorems. Aeneas's library is built on Mathlib, which uses
`Classical.choice`; `scripts/check-axioms.sh` allows exactly Lean's three standard axioms here and
fails on `sorryAx` or any other axiom (for example, an unmodelled external function). -/
#print axioms Refinement.quantile_refines
#print axioms Refinement.Aggregate.quantile_counted_refines
#print axioms Refinement.Aggregate.median_refines
#print axioms Refinement.Aggregate.base_refines
#print axioms Refinement.Arith.div_floor_spec
#print axioms Refinement.Arith.log2_spec
#print axioms Refinement.Arith.cap_at_spec
#print axioms Refinement.Priority.priority_refines
#print axioms Refinement.GateR.gate_refines
#print axioms Refinement.RankR.ahead_refines
