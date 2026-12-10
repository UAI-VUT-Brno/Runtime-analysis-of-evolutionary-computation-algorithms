import ECRuntimeMOCO.LOTZSourceObjectiveEvaluationCubic

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzSEMO_sourceExpectedEvaluations
#check @lotzSEMO_sourceExpectedEvaluations_cubic_sandwich

-- Frozen source-facing theorem signature: noncanonical starts are allowed,
-- full Pareto completion is in objective space, initial evaluation included.
example (n : Nat) (parent : ECRuntime.BitString n) (hn : 0 < n) :
    (1 : ENNReal) +
        ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
          lotzSEMO_sourceExpectedEvaluations n parent ∧
    lotzSEMO_sourceExpectedEvaluations n parent ≤
      (1 : ENNReal) + ENNReal.ofReal (3 * ((n : Real) + 1) ^ 3) :=
  lotzSEMO_sourceExpectedEvaluations_cubic_sandwich n parent hn
end ECRuntimeMOCOTest
