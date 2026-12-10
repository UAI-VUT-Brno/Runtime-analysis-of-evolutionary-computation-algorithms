import ECRuntimeMOCO.StageProof109Promoted
import ECRuntimeMOCOTest.StageProof108PromotedChecks
import ECRuntimeMOCOTest.LOTZCanonicalProposalMassUpperChecks
import ECRuntimeMOCOTest.LOTZCanonicalReverseObjectiveGeometryChecks
import ECRuntimeMOCOTest.OneMinMaxActualRowPushforwardChecks

namespace ECRuntimeMOCOTest
example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (k : Nat) (hp : population.Nonempty) (hn : 0 < n) :
    ECRuntimeMOCO.lotzCanonicalProposalMass population k ≤
      1 / (population.card : Real) :=
  ECRuntimeMOCO.lotzCanonicalProposalMass_le_inv_card population k hp hn

example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (nextWeights : Finset Nat) :
    ECRuntimeMOCO.oneMinMaxActualProjectedTransition population nextWeights =
      ∑ parent ∈ population, ∑ i : Fin n,
        if ECRuntimeMOCO.representedWeights
          (ECRuntimeMOCO.semoSelect ECRuntimeMOCO.oneMinMax population
            (ECRuntimeMOCO.oneBitOffspring parent i)) = nextWeights then
          1 / ((population.card : Real) * (n : Real)) else 0 :=
  ECRuntimeMOCO.oneMinMax_actualProjectedTransition_eq_choiceMass
    population nextWeights
end ECRuntimeMOCOTest
