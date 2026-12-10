import ECRuntimeMOCO.LOTZPreParetoSingletonKernelClosed
import ECRuntimeMOCO.LOTZGlobalParetoRetention
import ECRuntimeMOCO.LOTZCanonicalUniqueness

/-!
# M2-B4 -- genuine SEMO closure up to its FIRST Pareto point

Pass A: Prior to the first LOTZ Pareto point, the source SEMO algorithm
retains exactly one representative (the pre-Pareto one-bit comparability
and normalized-kernel support were independently HPC audited).  After a
Pareto point is discovered, its globally nondominated canonical genotype
cannot be discarded.  Hence the *stopped* invariant
    (archive is a singleton) OR (a Pareto point has appeared)
is forward-closed under every positive-probability transition of the actual
SEMO kernel.  Neither an artificial stochastic process nor independent
waiting times are used.

This directly supports a sharp 1/n drift argument until the first front
hit.  It does not yet prove the published O(n^2) expected hitting time.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- First discovery of any genuine LOTZ Pareto genotype.  The equality of
coordinate sum and n characterizes the canonical Pareto family. -/
def lotzFirstParetoTarget {n : Nat} :
    Set (Finset (ECRuntime.BitString n)) :=
  {population | ∃ parent ∈ population,
    (lotz parent).1 + (lotz parent).2 = n}

/-- A discovered Pareto point remains in the archive for *every* supported
successor of the original normalized SEMO transition matrix. -/
theorem lotz_firstParetoTarget_successor
    {n : Nat} (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n) (hfront : population ∈ lotzFirstParetoTarget)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    next ∈ lotzFirstParetoTarget := by
  classical
  obtain ⟨incumbent, hincumbent, hsum⟩ := hfront
  have hpop : population.Nonempty := ⟨incumbent, hincumbent⟩
  have hraw : semoTransitionWeight lotz population next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz population next hpop hn]
      using hweight
  obtain ⟨parent, _hparent, index, hnext⟩ :=
    semoTransitionWeight_has_choice lotz population next hraw
  have hcanonical : incumbent = canonicalLOTZ n (lotz incumbent).1 :=
    lotz_eq_canonical_of_coordinates_sum incumbent hsum
  have hlevel : (lotz incumbent).1 ≤ n := (lotz_coordinates_le incumbent).1
  have hrepresentative : canonicalLOTZ n (lotz incumbent).1 ∈ population := by
    simpa only [← hcanonical] using hincumbent
  have hkeep : canonicalLOTZ n (lotz incumbent).1 ∈
      semoSelect lotz population (oneBitOffspring parent index) :=
    canonicalLOTZ_persistent_under_semo population
      (oneBitOffspring parent index) (lotz incumbent).1
      hlevel hrepresentative
  refine ⟨incumbent, ?_, hsum⟩
  rw [← hnext, hcanonical]
  exact hkeep

/-- The actual pre-front phase stays in the singleton sector. Once the
front has been hit, the target is absorbing under real SEMO transitions. -/
theorem lotz_firstPareto_stopped_singleton_closed
    {n : Nat} (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hinv : population.card = 1 ∨ population ∈ lotzFirstParetoTarget)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    next.card = 1 ∨ next ∈ lotzFirstParetoTarget := by
  classical
  rcases hinv with hsingle | hfront
  · obtain ⟨parent, hpopulation⟩ := Finset.card_eq_one.mp hsingle
    subst population
    by_cases hpre : (lotz parent).1 + (lotz parent).2 < n
    · exact Or.inl (lotz_prePareto_singleton_kernel_successor_card
        parent next hn hpre hweight)
    · have hle := lotz_coordinates_sum_le parent
      have heq : (lotz parent).1 + (lotz parent).2 = n := by omega
      have hfront : ({parent} : Finset (ECRuntime.BitString n)) ∈
          lotzFirstParetoTarget := by
        exact ⟨parent, by simp, heq⟩
      exact Or.inr (lotz_firstParetoTarget_successor
        ({parent} : Finset (ECRuntime.BitString n)) next hn hfront hweight)
  · exact Or.inr (lotz_firstParetoTarget_successor
      population next hn hfront hweight)

end ECRuntimeMOCO
