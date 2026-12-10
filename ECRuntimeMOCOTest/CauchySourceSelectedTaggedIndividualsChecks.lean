import ECRuntimeMOCO.CauchySourceSelectedTaggedIndividuals
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @epSourceSelectedTaggedIndividuals
#check @epSourceSelectedTaggedIndividuals_injective
#check @epSourceSelectedTaggedIndividuals_mem_iff
example (k d : Nat) (parents offspring : Fin k → RealPoint d)
    (survivors : Finset (Fin (2 * k))) (i : Fin (2 * k)) :
    (i, epSourceFixedScaleContestants k d parents offspring i) ∈
        epSourceSelectedTaggedIndividuals k d parents offspring survivors ↔
      i ∈ survivors :=
  epSourceSelectedTaggedIndividuals_mem_iff k d parents offspring survivors i
end ECRuntimeMOCOTest
