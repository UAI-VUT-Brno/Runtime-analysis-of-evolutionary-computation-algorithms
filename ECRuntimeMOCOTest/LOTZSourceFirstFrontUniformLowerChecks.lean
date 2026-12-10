import ECRuntimeMOCO.LOTZSourceFirstFrontUniformLower
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
attribute [local instance] Classical.propDecidable
#check @lotzSEMO_anyFirstFrontPoint_runtimeSup_ge_cubic
#check @lotzSEMO_firstFrontGenotype_runtimeSup_ge_cubic
example (n k : Nat) (hn : 0 < n) (hk : k ≤ n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget (canonicalLOTZInterval n k k) :=
  lotzSEMO_anyFirstFrontPoint_runtimeSup_ge_cubic n k hn hk
example {n : Nat} (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hfront : (lotz parent).1 + (lotz parent).2 = n) :
    ENNReal.ofReal ((n : Real) ^ 2 * ((n : Real) + 1) / 8) ≤
      ECRuntime.runtimeSup (semoTotalTransition lotz)
        lotzFullCanonicalTarget ({parent} : Finset (ECRuntime.BitString n)) :=
  lotzSEMO_firstFrontGenotype_runtimeSup_ge_cubic parent hn hfront
end ECRuntimeMOCOTest
