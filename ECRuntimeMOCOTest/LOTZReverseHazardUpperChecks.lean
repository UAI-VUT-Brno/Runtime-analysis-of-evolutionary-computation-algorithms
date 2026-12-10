import ECRuntimeMOCO.LOTZReverseHazardUpper

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

example {n k : Nat} (hk : k ≤ n)
    (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    (∑ i : Fin n,
      (population.filter (fun parent =>
        oneBitOffspring parent i = canonicalLOTZ n k)).card) ≤ 2 :=
  lotzCanonical_total_proposal_pairs_le_two hk population hanti

example {n k : Nat} (hk : k ≤ n)
    (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population))
    (hpop : population.Nonempty) (hn : 0 < n) :
    lotzCanonicalProposalMass population k ≤
      2 / ((population.card : Real) * (n : Real)) :=
  lotzCanonicalProposalMass_le_two_div hk population hanti hpop hn

end ECRuntimeMOCOTest
