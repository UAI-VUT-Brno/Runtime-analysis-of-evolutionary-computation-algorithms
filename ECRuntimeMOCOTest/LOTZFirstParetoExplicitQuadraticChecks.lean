import ECRuntimeMOCO.LOTZFirstParetoExplicitQuadratic
attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCOTest
example {n : Nat} (hn : 0 < n) (parent : ECRuntime.BitString n) :
    ECRuntime.runtimeSup (ECRuntimeMOCO.semoTotalTransition ECRuntimeMOCO.lotz)
      ECRuntimeMOCO.lotzFirstParetoTarget ({parent} : Finset _) ≤
        ENNReal.ofReal ((n : Real) ^ 2) :=
  ECRuntimeMOCO.lotzSEMO_firstPareto_runtimeSup_le_n_sq hn parent
end ECRuntimeMOCOTest
