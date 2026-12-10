import ECRuntimeMOCO.LOTZSourceTwoPhaseInvariant
import ECRuntimeMOCO.LOTZIntervalMissingPotential

/-!
# M2-B5m — genuine source SEMO cardinality transitions are skip-free

Pass A (mathematics). By the owner-HPC-certified Proof114 all-choice and
positive-support results, every real one-bit SEMO transition from a nonempty
canonical LOTZ interval either retains that interval or extends precisely
one endpoint. Both extensions insert exactly one genuinely new canonical
point (certified interval cardinality lemmas). Thus the actual stochastic
matrix can NEVER decrease the archive size or skip a size, for any
positive-weight transition from a canonical interval. No selection of
canonical offspring is assumed, and all rejected mutations are included.

This is the necessary size-process support theorem before establishing
residence/hitting-time lower bounds from the actual M2-B5l hazard. Neither
geometric independence nor an unproved Markov lumpability assumption is
introduced. B5l is independently undergoing its Proof116 statement-preserving
repair and is NOT needed to prove this skip-free property.

Pass B (Lean). Reuse certified `canonicalLOTZInterval_actual_positive_successor_closed`
and `canonicalLOTZInterval_{lower,upper}_card_step`. The theorem is a
new UNVERIFIED candidate pending owner-HPC exact-type and axiom gates.
-/

namespace ECRuntimeMOCO

/-- The actual normalized SEMO kernel can change the size of a canonical
LOTZ archive by exactly zero or one, never by a larger jump or a decrease.
This is a one-step support fact for the genuine genotype population process. -/
theorem canonicalLOTZInterval_actual_positive_successor_card
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n)
    (next : Finset (ECRuntime.BitString n))
    (hweight : semoTotalTransition lotz
       (canonicalLOTZInterval n lo hi) next ≠ 0) :
    next.card = (canonicalLOTZInterval n lo hi).card ∨
      next.card = (canonicalLOTZInterval n lo hi).card + 1 := by
  rcases canonicalLOTZInterval_actual_positive_successor_closed
      n lo hi hlo hhi hn next hweight with hsame | ⟨hleft, hnext⟩ | ⟨hright, hnext⟩
  · left
    rw [hsame]
  · right
    rw [hnext]
    exact canonicalLOTZInterval_lower_card_step n lo hi hleft hlo hhi
  · right
    rw [hnext]
    exact canonicalLOTZInterval_upper_card_step n lo hi hlo hright

end ECRuntimeMOCO
