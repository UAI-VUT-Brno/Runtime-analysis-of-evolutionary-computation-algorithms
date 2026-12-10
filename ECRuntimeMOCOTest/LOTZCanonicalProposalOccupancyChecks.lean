import ECRuntimeMOCO.LOTZCanonicalProposalOccupancy

namespace ECRuntimeMOCOTest
example (n k : Nat) (population : Finset (ECRuntime.BitString n))
    (i : Fin n) :
    (population.filter (fun x =>
      ECRuntimeMOCO.oneBitOffspring x i =
        ECRuntimeMOCO.canonicalLOTZ n k)).card ≤ 1 := by
  exact ECRuntimeMOCO.lotzCanonical_proposal_parent_filter_card_le_one
    n k population i

example (n k : Nat) (population : Finset (ECRuntime.BitString n)) :
    (∑ i : Fin n, (population.filter (fun x =>
      ECRuntimeMOCO.oneBitOffspring x i =
        ECRuntimeMOCO.canonicalLOTZ n k)).card) ≤ n := by
  exact ECRuntimeMOCO.lotzCanonical_total_proposal_pairs_le_dim n k population
end ECRuntimeMOCOTest
