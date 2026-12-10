import ECRuntimeMOCO.LOTZCanonicalProposalNeighbors
namespace ECRuntimeMOCOTest
example (n k : Nat) (parent : ECRuntime.BitString n) (i : Fin n) :
    ECRuntimeMOCO.oneBitOffspring parent i =
      ECRuntimeMOCO.canonicalLOTZ n k ↔
      parent = ECRuntimeMOCO.oneBitOffspring
        (ECRuntimeMOCO.canonicalLOTZ n k) i :=
  ECRuntimeMOCO.lotzCanonical_proposal_parent_iff n k parent i
end ECRuntimeMOCOTest
