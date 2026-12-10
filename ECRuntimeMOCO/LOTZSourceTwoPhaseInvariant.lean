import ECRuntimeMOCO.LOTZFirstParetoStoppedClosure
import ECRuntimeMOCO.LOTZCanonicalIntervalKernelClosed

/-!
# M2-B5k — a source-reachable, genuinely two-phase SEMO invariant

Pass A (mathematics). Start with precisely one arbitrary bitstring, as in
Laumanns--Thiele--Zitzler's original one-bit SEMO. Its LOTZ score sum is
at most n. Before the FIRST canonical front point, the true archive is a
singleton after every choice (certified pre-Pareto singleton kernel). At
its first front hit, this singleton must be canonical: an individual with
LO+TZ=n is exactly canonicalLOTZ n LO. Hence the first front state is the
one-point canonical interval [k,k]. From a nonempty canonical interval,
the newly certified actual normalized source kernel moves only to that
same interval or an immediate left/right extension. Thus the union of
pre-front singletons and canonical intervals is closed under EVERY
positive-probability transition of the original finite SEMO matrix.

This removes the major noncanonical-archive ambiguity in the proof of
source Lemma 2, and it connects the original singleton initialization to
the post-front interval process. It does NOT yet prove the stopped-process
residence-time lower bound or a distribution for the first hitting time.

Pass B. Reuse the owner-HPC-certified `lotz_prePareto_singleton_kernel_successor_card`,
`lotz_eq_canonical_of_coordinates_sum`, `lotz_coordinates_sum_le`, and the
Proof114-certified actual `canonicalLOTZInterval_actual_positive_successor_closed`.
No proxy algorithm, independent waiting times, or unproved sampling axiom.
-/

namespace ECRuntimeMOCO

/-- Source-reachable two-phase state class: pre-Pareto singleton OR an
entirely canonical contiguous Pareto archive. It is not the set of all
Pareto-antichain archives. -/
def lotzSourceTwoPhaseState (n : Nat)
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  (∃ parent : ECRuntime.BitString n,
    population = {parent} ∧ (lotz parent).1 + (lotz parent).2 < n) ∨
  (∃ lo hi : Nat, lo ≤ hi ∧ hi ≤ n ∧
    population = canonicalLOTZInterval n lo hi)

/-- Every actual singleton initialization belongs to the source-reachable
two-phase class, including an initially Pareto-optimal genotype. -/
theorem lotzSourceTwoPhaseState_initial (n : Nat)
    (parent : ECRuntime.BitString n) :
    lotzSourceTwoPhaseState n ({parent} : Finset (ECRuntime.BitString n)) := by
  classical
  have hbound := lotz_coordinates_sum_le parent
  by_cases hpre : (lotz parent).1 + (lotz parent).2 < n
  · exact Or.inl ⟨parent, rfl, hpre⟩
  · have hfront : (lotz parent).1 + (lotz parent).2 = n := by omega
    have hcanon : parent = canonicalLOTZ n (lotz parent).1 :=
      lotz_eq_canonical_of_coordinates_sum parent hfront
    have hk : (lotz parent).1 ≤ n := (lotz_coordinates_le parent).1
    right
    refine ⟨(lotz parent).1, (lotz parent).1, le_rfl, hk, ?_⟩
    calc
      ({parent} : Finset (ECRuntime.BitString n)) =
          {canonicalLOTZ n (lotz parent).1} :=
        congrArg (fun x : ECRuntime.BitString n =>
          ({x} : Finset (ECRuntime.BitString n))) hcanon
      _ = canonicalLOTZInterval n (lotz parent).1 (lotz parent).1 := by
        simp [canonicalLOTZInterval]

/-- Upon the FIRST discovery of the genuine LOTZ front, an actual SEMO
singleton-started transition has a singleton canonical interval as next
state, not an archive with noncanonical incumbents. -/
theorem lotzSourceTwoPhaseState_first_front_enter
    {n : Nat} (parent : ECRuntime.BitString n)
    (next : Finset (ECRuntime.BitString n))
    (hn : 0 < n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n)
    (hweight : semoTotalTransition lotz ({parent} : Finset _) next ≠ 0)
    (hfront : next ∈ lotzFirstParetoTarget) :
    ∃ k : Nat, k ≤ n ∧ next = canonicalLOTZInterval n k k := by
  classical
  have hcard := lotz_prePareto_singleton_kernel_successor_card
    parent next hn hpre hweight
  obtain ⟨child, hnext⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨front, hmem, hsum⟩ := hfront
  have hfrontchild : front = child := by
    simpa only [hnext, Finset.mem_singleton] using hmem
  have hcanon : front = canonicalLOTZ n (lotz front).1 :=
    lotz_eq_canonical_of_coordinates_sum front hsum
  have hk : (lotz front).1 ≤ n := (lotz_coordinates_le front).1
  refine ⟨(lotz front).1, hk, ?_⟩
  calc
    next = {child} := hnext
    _ = {front} := by rw [hfrontchild]
    _ = {canonicalLOTZ n (lotz front).1} :=
      congrArg (fun x : ECRuntime.BitString n =>
        ({x} : Finset (ECRuntime.BitString n))) hcanon
    _ = canonicalLOTZInterval n (lotz front).1 (lotz front).1 := by
      simp [canonicalLOTZInterval]

/-- The original normalized genotype-level one-bit SEMO matrix preserves
the complete source-reachable two-phase class at EVERY nonzero successor.
The initial state can be arbitrary; no canonical-only mutation is assumed. -/
theorem lotzSourceTwoPhaseState_positive_successor
    (n : Nat) (hn : 0 < n)
    (population next : Finset (ECRuntime.BitString n))
    (hinv : lotzSourceTwoPhaseState n population)
    (hweight : semoTotalTransition lotz population next ≠ 0) :
    lotzSourceTwoPhaseState n next := by
  classical
  rcases hinv with ⟨parent, hpop, hpre⟩ | ⟨lo, hi, hlo, hhi, hpop⟩
  · subst population
    have hcard : next.card = 1 :=
      lotz_prePareto_singleton_kernel_successor_card
        parent next hn hpre hweight
    by_cases hfront : next ∈ lotzFirstParetoTarget
    · obtain ⟨k, hk, hnext⟩ :=
        lotzSourceTwoPhaseState_first_front_enter
          parent next hn hpre hweight hfront
      exact Or.inr ⟨k, k, le_rfl, hk, hnext⟩
    · obtain ⟨child, hnext⟩ := Finset.card_eq_one.mp hcard
      have hbound : (lotz child).1 + (lotz child).2 ≤ n :=
        lotz_coordinates_sum_le child
      have hprechild : (lotz child).1 + (lotz child).2 < n := by
        by_contra hnot
        have hsum : (lotz child).1 + (lotz child).2 = n := by omega
        apply hfront
        refine ⟨child, ?_, hsum⟩
        rw [hnext]
        simp
      exact Or.inl ⟨child, hnext, hprechild⟩
  · subst population
    rcases canonicalLOTZInterval_actual_positive_successor_closed
      n lo hi hlo hhi hn next hweight with hsame | ⟨hleft, hl⟩ | ⟨hright, hr⟩
    · exact Or.inr ⟨lo, hi, hlo, hhi, hsame⟩
    · exact Or.inr ⟨lo - 1, hi, by omega, hhi, hl⟩
    · exact Or.inr ⟨lo, hi + 1, by omega, by omega, hr⟩

end ECRuntimeMOCO
