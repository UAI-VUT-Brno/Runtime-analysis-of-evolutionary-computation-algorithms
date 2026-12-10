import ECRuntimeMOCO.LOTZPreParetoBoundaryComparable
import ECRuntimeMOCO.LOTZPreParetoSingletonSelect

/-! M2 critical first-phase invariant, local genuine SEMO update:
when a singleton's LOTZ genotype is not Pareto optimal, **every** actual
one-bit offspring retains singleton archive cardinality. The next
critical obligation is lifting this one-step result through the genuine
transition kernel until the first Pareto state; this statement does not
assume that the whole process stays singleton. -/
namespace ECRuntimeMOCO

/-- Source SEMO cannot enlarge a pre-Pareto singleton in one mutation step. -/
theorem lotz_prePareto_oneBit_select_singleton
    {n : Nat} (parent : ECRuntime.BitString n) (i : Fin n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n) :
    (semoSelect lotz ({parent} : Finset (ECRuntime.BitString n))
       (oneBitOffspring parent i)).card = 1 := by
  exact lotz_comparable_select_singleton parent (oneBitOffspring parent i)
    (lotz_prePareto_all_oneBit_comparable parent i hpre)

end ECRuntimeMOCO
