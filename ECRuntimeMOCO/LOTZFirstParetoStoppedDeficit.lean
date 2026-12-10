import ECRuntimeMOCO.LOTZFirstParetoStoppedClosure
import ECRuntimeMOCO.LOTZUnseededMaxDeficit
import ECRuntimeMOCO.LOTZPreParetoSingletonSharpMass

/-!
# M2-B4: stopped potential for sharp *first Pareto point* runtime

Pass A. Before the first Pareto point, the original LOTZ SEMO archive is
one singleton and every genuinely supported transition preserves a
singleton or hits the front. A stopped potential must become zero when
*any* canonical Pareto genotype is found, rather than only at all-ones.
Outside the target it is the already certified LeadingOnes deficit
`n - maxLeadingOnes(P)`. Its strict decrease and monotonicity are inherited
from the actual normalized kernel, not from a fictitious one-state chain.
The source O(n^2) theorem further requires an actual expected-drift bound
and an application of the existing finite-state runtime theorem: those are
not asserted by the construction of this stopped potential alone.

Pass B. Reuse verified `lotz_maxLeadingLevel_mono_of_positive_transition`,
`lotz_firstCanonicalDeficit_mono_of_positive_transition` and the Proof 96
stopped closure. All statements concern *positive mass* genuine transitions.
-/

attribute [local instance] Classical.propDecidable
namespace ECRuntimeMOCO

/-- Deficit before the first Pareto genotype, zero once that target is hit.
This is different from the all-ones first-canonical deficit. -/
noncomputable def lotzFirstParetoStoppedDeficit {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Nat :=
  if population ∈ lotzFirstParetoTarget then 0
  else lotzFirstCanonicalDeficit population

/-- Source-faithful stopping on *any* first Pareto point. -/
theorem lotz_firstParetoStoppedDeficit_zero {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hfront : population ∈ lotzFirstParetoTarget) :
    lotzFirstParetoStoppedDeficit population = 0 := by
  simp [lotzFirstParetoStoppedDeficit, hfront]

/-- Under every supported SEMO step, the first-front-stopped deficit
cannot increase while the genuine pre-front singleton invariant holds. -/
theorem lotz_firstParetoStoppedDeficit_mono_of_positive_transition {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hinv : population.card = 1 ∨ population ∈ lotzFirstParetoTarget)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzFirstParetoStoppedDeficit next ≤
      lotzFirstParetoStoppedDeficit population := by
  classical
  by_cases hfront : population ∈ lotzFirstParetoTarget
  · have hnext := lotz_firstParetoTarget_successor
      population next hn hfront hweight
    simp [lotzFirstParetoStoppedDeficit, hfront, hnext]
  · have hsingle : population.card = 1 := hinv.resolve_right hfront
    obtain ⟨parent, hpopulation⟩ := Finset.card_eq_one.mp hsingle
    have hpop : population.Nonempty := by
      simp [hpopulation]
    have hmono := lotz_firstCanonicalDeficit_mono_of_positive_transition
      population next hn hpop hweight
    by_cases hnext : next ∈ lotzFirstParetoTarget
    · simp only [lotzFirstParetoStoppedDeficit, if_pos hnext,
          if_neg hfront]
      omega
    · simpa only [lotzFirstParetoStoppedDeficit,
          if_neg hnext, if_neg hfront] using hmono

/-- A proper pre-front singleton has a strictly positive stopped deficit.
This is essential: the all-ones endpoint already belongs to the front. -/
theorem lotz_firstParetoStoppedDeficit_pos_singleton {n : Nat}
    (parent : ECRuntime.BitString n)
    (hpre : ({parent} : Finset (ECRuntime.BitString n)) ∉
      lotzFirstParetoTarget) :
    0 < lotzFirstParetoStoppedDeficit
      ({parent} : Finset (ECRuntime.BitString n)) := by
  have hnot : ECRuntime.allOnes n ∉
      ({parent} : Finset (ECRuntime.BitString n)) := by
    intro hmem
    have heq : parent = ECRuntime.allOnes n :=
      (Finset.mem_singleton.mp hmem).symm
    have hsum : (lotz parent).1 + (lotz parent).2 = n := by
      simp [heq]
    exact hpre ⟨parent, by simp, hsum⟩
  have hpop : ({parent} : Finset (ECRuntime.BitString n)).Nonempty := by simp
  have hlt : lotzMaxLeadingLevel
      ({parent} : Finset (ECRuntime.BitString n)) < n := by
    have hneq : lotzMaxLeadingLevel
        ({parent} : Finset (ECRuntime.BitString n)) ≠ n := by
      intro heq
      exact hnot ((lotz_maxLeadingLevel_eq_dim_iff _ hpop).mp heq)
    have hle := lotz_maxLeadingLevel_le_dim
      ({parent} : Finset (ECRuntime.BitString n))
    omega
  simp only [lotzFirstParetoStoppedDeficit, if_neg hpre,
    lotzFirstCanonicalDeficit]
  omega

/-- The genuine SEMO row makes strict maximal-LeadingOnes progress with
probability at least 1/n throughout the pre-front singleton sector.
This is the exact input for the stopped first-hit drift, not a surrogate
population-restricted transition matrix. -/
theorem lotz_firstPareto_singleton_strictMaxMass_ge {n : Nat}
    (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hnotfront : ({parent} : Finset (ECRuntime.BitString n)) ∉
      lotzFirstParetoTarget) :
    (1 / (n : Real) : Real) ≤
      lotzFirstPhaseStrictMaxMass
        ({parent} : Finset (ECRuntime.BitString n)) := by
  have hne : (lotz parent).1 + (lotz parent).2 ≠ n := by
    intro heq
    exact hnotfront ⟨parent, by simp, heq⟩
  have hle := lotz_coordinates_sum_le parent
  have hpre : (lotz parent).1 + (lotz parent).2 < n := by omega
  exact lotz_prePareto_singleton_sharp_progress_mass parent hn hpre

end ECRuntimeMOCO
