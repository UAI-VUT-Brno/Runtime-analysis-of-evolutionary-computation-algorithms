import ECRuntimeMOCO.LOTZCanonicalProposalOccupancy

/-!
# M2-B5c — true uniform SEMO canonical proposal probability bound

Pass A. A genuine one-bit SEMO evaluation selects one of `|population|`
actual stored parents uniformly, then one of the n coordinates uniformly.
The probability of proposing an arbitrary specified canonical LOTZ point
is exactly the weighted sum of successful parent/bit pairs, not an
assumption that all parents are canonical. Certified B5b bounds this
count by n for *every* archive, hence the proposal probability by 1/|P|
for any nonempty archive and positive dimension.

This is a valid algorithm-level one-step probability upper bound but still
TOO WEAK for the published full-front cubic lower bound: additional
reachability/occupancy restrictions or an occupation-time argument are
required. Proposing the canonical point also need not mean accepting it,
so the full-front runtime theorem is not claimed here.

Pass B. Reuse B5b, finite-sum filtering, monotonicity of multiplication,
and real field algebra; no unverified algorithmic invariant. HPC pending.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Exact one-step probability mass of proposing the specified canonical
LOTZ genotype in the original uniform parent/one-coordinate experiment. -/
noncomputable def lotzCanonicalProposalMass {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat) : Real :=
  ∑ i : Fin n, ∑ parent ∈ population,
    if oneBitOffspring parent i = canonicalLOTZ n k then
      1 / ((population.card : Real) * (n : Real)) else 0

/-- The actual canonical proposal mass is at most the reciprocal parent
count; all possibly noncanonical reverse-neighbor parents are included. -/
theorem lotzCanonicalProposalMass_le_inv_card {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hpop : population.Nonempty) (hn : 0 < n) :
    lotzCanonicalProposalMass population k ≤ 1 / (population.card : Real) := by
  classical
  let c : Real := 1 / ((population.card : Real) * (n : Real))
  have hc : 0 ≤ c := by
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
          oneBitOffspring parent i = canonicalLOTZ n k)).card : Real)) ≤
        (n : Real) := by
    exact_mod_cast lotzCanonical_total_proposal_pairs_le_dim n k population
  have hpc : (population.card : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hpop))
  have hnr : (n : Real) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  calc
    lotzCanonicalProposalMass population k =
        (∑ i : Fin n,
          ((population.filter (fun parent =>
            oneBitOffspring parent i = canonicalLOTZ n k)).card : Real)) * c := hmass
    _ ≤ (n : Real) * c := mul_le_mul_of_nonneg_right hcounts hc
    _ = 1 / (population.card : Real) := by
      dsimp [c]
      field_simp [hpc, hnr]

end ECRuntimeMOCO
