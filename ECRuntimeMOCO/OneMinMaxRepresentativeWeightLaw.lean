import ECRuntimeMOCO.OneMinMaxBoundaryMultiplicity
import ECRuntimeMOCO.OneMinMaxOneBitNeighbors

/-!
# M3-B6: eliminate representative ambiguity for the projected one-bit law

Mathematical pass: the published algorithm's objective vector on OneMinMax
is determined by the Hamming weight. Every genotype of the same weight
has exactly the same number of legal flips leading one level up and one
level down. Therefore replacing a tied genotype representative cannot
alter the *next-weight distribution conditional on that parent weight*.
This does not automatically prove equivalence of the source's whole
archive Markov chains; a projected-lumpability/coupling theorem and an
algorithm-level tie-policy check remain necessary.

Lean pass: use audited OneMinMax zero/one position cardinalities. Preserve
the two directions separately to make the exact conditional law clear.
-/

namespace ECRuntimeMOCO

/-- All representatives of one OneMinMax objective have identical
multiplicities for upward and downward genuine single-bit mutation. -/
theorem oneMinMax_equalWeight_mutationDirectionMultiplicity
    {n : Nat} (x y : ECRuntime.BitString n)
    (heq : ECRuntime.oneCount x = ECRuntime.oneCount y) :
    (ECRuntime.zeroPositions x).card = (ECRuntime.zeroPositions y).card ∧
    (oneMinMaxOnePositions x).card = (oneMinMaxOnePositions y).card := by
  constructor
  · rw [oneMinMax_upper_successful_index_count,
        oneMinMax_upper_successful_index_count, heq]
  · rw [oneMinMax_lower_successful_index_count,
        oneMinMax_lower_successful_index_count, heq]

/-- Conditional mutation weights of an objective-tied representative agree
in each direction under the source's uniform bit choice (n > 0). -/
theorem oneMinMax_equalWeight_mutationDirectionProbability
    {n : Nat} (x y : ECRuntime.BitString n)
    (heq : ECRuntime.oneCount x = ECRuntime.oneCount y) :
    ((ECRuntime.zeroPositions x).card : Real) / (n : Real) =
      ((ECRuntime.zeroPositions y).card : Real) / (n : Real) ∧
    ((oneMinMaxOnePositions x).card : Real) / (n : Real) =
      ((oneMinMaxOnePositions y).card : Real) / (n : Real) := by
  rcases oneMinMax_equalWeight_mutationDirectionMultiplicity x y heq with
    ⟨hzero, hone⟩
  constructor
  · rw [hzero]
  · rw [hone]

end ECRuntimeMOCO
