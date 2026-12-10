import ECRuntimeMOCO.LOTZReverseFullAntichainOccupancy
import ECRuntimeMOCO.LOTZCanonicalProposalMassUpper

/-!
# M2-B5h — full antichain occupancy to the genuine canonical proposal hazard

Pass A. Uniform LOTZ SEMO chooses one real stored parent and then one bit.
For a specified canonical target, involutivity of the one-bit mutation
forces at most one parent per coordinate. The certified antichain invariant
and the boundary-inclusive occupancy candidate bound the number of occupied
reverse coordinates by two, even with noncanonical parents. Dividing the
count by |P| * n gives an upper bound for a *proposal*, not an accepted
front discovery. The proof applies only to archives satisfying the actual
objective-antichain invariant; that invariant is separately certified for
the original semoSelect transition. No i.i.d. trials or canonical-only
archive assumption is used.

The full-front Omega(n^3) theorem still needs a process-level estimate of
archive-size occupation times and of the time until all missing objective
values have been discovered. It does not follow from a pointwise hazard
bound alone.

Pass B. Reuse the exact reverse parent iff, previous per-coordinate
counting result, M2-B5g boundary-inclusive at-most-two occupancy, and the
existing genuine normalized `lotzCanonicalProposalMass` definition.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The total number of actual parent/bit proposals of the canonical
LOTZ genotype is at most two in any objective Pareto-antichain archive. -/
theorem lotzCanonical_total_proposal_pairs_le_two {n k : Nat}
    (hk : k ≤ n) (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    (∑ i : Fin n,
      (population.filter (fun parent =>
        oneBitOffspring parent i = canonicalLOTZ n k)).card) ≤ 2 := by
  classical
  have hpoint (i : Fin n) :
      (population.filter (fun parent =>
        oneBitOffspring parent i = canonicalLOTZ n k)).card =
        if oneBitOffspring (canonicalLOTZ n k) i ∈ population then 1 else 0 := by
    by_cases hmem : oneBitOffspring (canonicalLOTZ n k) i ∈ population
    · have hset :
          population.filter (fun parent =>
            oneBitOffspring parent i = canonicalLOTZ n k) =
            {oneBitOffspring (canonicalLOTZ n k) i} := by
        ext parent
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hp
          exact (lotzCanonical_proposal_parent_iff n k parent i).mp hp.2
        · intro hp
          subst parent
          exact ⟨hmem, (lotzCanonical_proposal_parent_iff n k _ i).mpr rfl⟩
      simp [hset, hmem]
    · have hset :
          population.filter (fun parent =>
            oneBitOffspring parent i = canonicalLOTZ n k) = ∅ := by
        ext parent
        constructor
        · intro hp
          have hp' := Finset.mem_filter.mp hp
          exact (hmem
            ((lotzCanonical_proposal_parent_iff n k parent i).mp hp'.2 ▸ hp'.1)).elim
        · intro hp
          simp at hp
      simp [hset, hmem]
  calc
    (∑ i : Fin n,
      (population.filter (fun parent =>
        oneBitOffspring parent i = canonicalLOTZ n k)).card) =
        ∑ i : Fin n,
          if oneBitOffspring (canonicalLOTZ n k) i ∈ population then 1 else 0 := by
            simp_rw [hpoint]
    _ = ((Finset.univ : Finset (Fin n)).filter
          (fun i => oneBitOffspring (canonicalLOTZ n k) i ∈ population)).card := by
            simp
    _ ≤ 2 := lotzCanonical_reverse_present_indices_card_le_two hk population hanti

/-- Genuine uniformly sampled canonical proposal mass is at most
2/(n*|P|) for a positive dimension and nonempty Pareto-antichain archive.
This is an immediate per-step proposal bound, NOT a full-front runtime
lower bound or a bound on the probability of accepting a new objective. -/
theorem lotzCanonicalProposalMass_le_two_div {n k : Nat}
    (hk : k ≤ n) (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population))
    (hpop : population.Nonempty) (hn : 0 < n) :
    lotzCanonicalProposalMass population k ≤
      2 / ((population.card : Real) * (n : Real)) := by
  classical
  let c : Real := 1 / ((population.card : Real) * (n : Real))
  have hc : 0 ≤ c := by
    have hpc : (0 : Real) < (population.card : Real) := by
      exact_mod_cast (Finset.card_pos.mpr hpop)
    have hnr : (0 : Real) < (n : Real) := by
      exact_mod_cast hn
    dsimp [c]
    positivity
  have hfilter (i : Fin n) :
      (∑ parent ∈ population,
        if oneBitOffspring parent i = canonicalLOTZ n k then c else 0) =
      ((population.filter (fun parent =>
        oneBitOffspring parent i = canonicalLOTZ n k)).card : Real) * c := by
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hmass : lotzCanonicalProposalMass population k =
      (∑ i : Fin n,
        ((population.filter (fun parent =>
          oneBitOffspring parent i = canonicalLOTZ n k)).card : Real)) * c := by
    unfold lotzCanonicalProposalMass
    change (∑ i : Fin n, ∑ parent ∈ population,
      if oneBitOffspring parent i = canonicalLOTZ n k then c else 0) = _
    simp_rw [hfilter]
    rw [Finset.sum_mul]
  have hcounts :
      (∑ i : Fin n,
        ((population.filter (fun parent =>
          oneBitOffspring parent i = canonicalLOTZ n k)).card : Real)) ≤ 2 := by
    exact_mod_cast lotzCanonical_total_proposal_pairs_le_two hk population hanti
  calc
    lotzCanonicalProposalMass population k =
        (∑ i : Fin n,
          ((population.filter (fun parent =>
            oneBitOffspring parent i = canonicalLOTZ n k)).card : Real)) * c := hmass
    _ ≤ (2 : Real) * c := mul_le_mul_of_nonneg_right hcounts hc
    _ = 2 / ((population.card : Real) * (n : Real)) := by
      dsimp [c]
      ring

end ECRuntimeMOCO
