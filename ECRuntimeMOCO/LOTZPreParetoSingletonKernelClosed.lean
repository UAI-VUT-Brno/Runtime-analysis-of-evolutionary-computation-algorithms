import ECRuntimeMOCO.LOTZPreParetoOneBitSingleton
import ECRuntimeMOCO.OneMinMaxConcreteDrift

/-!
M2 / Laumanns-Thiele-Zitzler (2004): pre-Pareto singleton ARCHIVE
closure under the actual normalized SEMO kernel, not only under a fixed
one-bit choice. This is conditional on the source singleton's objective
vector remaining off the Pareto front. The next critical obligation is
iterating this closed property up to the random first-front hitting time
and proving the sharp first-phase runtime bound.

This module depends on the independent, as-yet-unverified Proof89 all-bit
comparability and singleton-step candidates. No result is promoted before
all three HPC gates pass.
-/
namespace ECRuntimeMOCO

/-- Any positive-weight successor of an actual pre-Pareto singleton
archive is again a singleton. There is no artificial transition kernel. -/
theorem lotz_prePareto_singleton_kernel_successor_card
    {n : Nat} (parent : ECRuntime.BitString n)
    (next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hweight : semoTotalTransition lotz
      ({parent} : Finset (ECRuntime.BitString n)) next ≠ 0) :
    next.card = 1 := by
  have hpop : ({parent} : Finset (ECRuntime.BitString n)).Nonempty := by simp
  have hraw : semoTransitionWeight lotz
      ({parent} : Finset (ECRuntime.BitString n)) next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz _ next hpop hn] using hweight
  obtain ⟨selected, hselected, index, hnext⟩ :=
    semoTransitionWeight_has_choice lotz
      ({parent} : Finset (ECRuntime.BitString n)) next hraw
  have heq : selected = parent := Finset.mem_singleton.mp hselected
  subst selected
  rw [← hnext]
  exact lotz_prePareto_oneBit_select_singleton parent index hpre

/-- Actual SEMO assigns zero mass to all successors violating singleton
cardinality while the unique current parent is pre-Pareto. -/
theorem lotz_prePareto_singleton_bad_successor_mass_zero
    {n : Nat} (parent : ECRuntime.BitString n)
    (next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hbad : next.card ≠ 1) :
    semoTotalTransition lotz
      ({parent} : Finset (ECRuntime.BitString n)) next = 0 := by
  by_contra hweight
  exact hbad (lotz_prePareto_singleton_kernel_successor_card
    parent next hn hpre hweight)

end ECRuntimeMOCO
