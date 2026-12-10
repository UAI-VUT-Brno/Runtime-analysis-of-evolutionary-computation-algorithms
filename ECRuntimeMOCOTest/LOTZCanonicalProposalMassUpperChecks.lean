import ECRuntimeMOCO.LOTZCanonicalProposalMassUpper
namespace ECRuntimeMOCOTest
example {n : Nat} (population : Finset (ECRuntime.BitString n))
    (k : Nat) (hpop : population.Nonempty) (hn : 0 < n) :
    ECRuntimeMOCO.lotzCanonicalProposalMass population k ≤
      1 / (population.card : Real) :=
  ECRuntimeMOCO.lotzCanonicalProposalMass_le_inv_card population k hpop hn
end ECRuntimeMOCOTest
