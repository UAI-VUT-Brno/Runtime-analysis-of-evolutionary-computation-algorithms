import ECRuntimeMOCO.LOTZSourceTwoPhaseInvariant
import ECRuntimeMOCO.LOTZReverseHazardUpper

/-!
# M2-B5l — quantitative growth hazard for the *actual* source LOTZ SEMO

Pass A (mathematics).  Proof115 certified that the true SEMO process,
started at one arbitrary genotype, stays in a pre-front singleton until it
first enters the Pareto front; from then on its population is a contiguous
canonical interval.  Proof114 certified that at such an interval every
actual one-bit choice either keeps the archive or extends one endpoint.

For a true extension to a *specified* new canonical endpoint z, selection
must insert z, which was absent from the old interval. The source `semoSelect`
can never introduce a genotype except the actual mutated child. Therefore
all parent/bit choices reaching that extension must *propose z*. The
certified boundary-inclusive reverse-neighbor antichain hazard bounds its
probability by 2/(n*|P|), even though the source kernel includes all possible
parent genotypes and rejected mutations.  Since there are at most two
extension directions, the sum of their masses is at most 4/(n*|P|).

The bound is deliberately NONSHARP but sufficient for an Omega(n^3)
second-phase waiting-time lower bound after an occupation/hitting-time
recursion (still OPEN). A sharper 1/(n*|P|) per endpoint could follow
from unique canonical predecessor counting but is unnecessary for order.
No independent waiting-time assumption or proxy mutation kernel is used.

Pass B. Reuse the certified *actual* transition row identity, the Proof114
antichain reverse-neighbor proposal mass bound, canonical interval
freshness, and Mathlib finite-sum comparison. Do not change certified modules.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- The original SEMO survivor selection cannot introduce a previously
missing genotype except as the current actual mutation child. -/
private theorem semoSelect_fresh_member_eq_child {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population : Finset (ECRuntime.BitString n))
    (child fresh : ECRuntime.BitString n)
    (hmissing : fresh ∉ population)
    (hnext : fresh ∈ semoSelect fitness population child) :
    fresh = child := by
  classical
  by_cases hreject : ∃ parent ∈ population,
      weakDominates (fitness parent) (fitness child)
  · have heq := semoSelect_rejected fitness population child hreject
    rw [heq] at hnext
    exact False.elim (hmissing hnext)
  · have hins : fresh ∈ insert child (population.filter
        (fun parent => ¬ strictDominates (fitness child) (fitness parent))) := by
      simpa [semoSelect, hreject] using hnext
    rcases Finset.mem_insert.mp hins with hchild | hresident
    · exact hchild
    · exact False.elim (hmissing ((Finset.mem_filter.mp hresident).1))

/-- Every actual transition to a state containing a genuinely new genotype
is bounded by the original uniform probability of proposing that genotype.
This is a real SEMO weight inequality, not an assumption on successful draws. -/
private theorem semoTransitionWeight_le_new_child_proposal {n : Nat}
    (fitness : ECRuntime.BitString n → Nat × Nat)
    (population next : Finset (ECRuntime.BitString n))
    (fresh : ECRuntime.BitString n)
    (hmissing : fresh ∉ population) (hpresent : fresh ∈ next) :
    semoTransitionWeight fitness population next ≤
      (∑ parent ∈ population, ∑ index : Fin n,
        if oneBitOffspring parent index = fresh then
          1 / ((population.card : Real) * (n : Real)) else 0) := by
  classical
  unfold semoTransitionWeight
  apply Finset.sum_le_sum
  intro parent hp
  apply Finset.sum_le_sum
  intro index hi
  by_cases hstep :
      semoSelect fitness population (oneBitOffspring parent index) = next
  · have hchild : fresh = oneBitOffspring parent index :=
      semoSelect_fresh_member_eq_child fitness population
        (oneBitOffspring parent index) fresh hmissing
        (by rw [hstep]; exact hpresent)
    simpa only [if_pos hstep, if_pos hchild.symm] using
      (le_refl (1 / ((population.card : Real) * (n : Real))))
  · simp only [if_neg hstep]
    split_ifs <;> positivity

/-- A real population of canonical Pareto genotypes forms an objective
antichain. This discharges, rather than assumes, the hypothesis needed by
the certified two-chain proposal hazard. -/
private theorem canonicalLOTZInterval_objective_antichain
    (n lo hi : Nat) (hhi : hi ≤ n) :
    IsArchiveAntichain
      (populationImage lotz (canonicalLOTZInterval n lo hi)) := by
  classical
  intro a ha b hb hdom
  change a ∈ (canonicalLOTZInterval n lo hi).image lotz at ha
  change b ∈ (canonicalLOTZInterval n lo hi).image lotz at hb
  obtain ⟨pa, hpa, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hpa
  obtain ⟨pb, hpb, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp hpb
  have hi : i ≤ n := ((Finset.mem_Icc.mp hi').2).trans hhi
  have hj : j ≤ n := ((Finset.mem_Icc.mp hj').2).trans hhi
  have hji : j = i :=
    (canonicalLOTZ_weakDominates_iff n j i hj hi).mp hdom.1
  subst j
  exact hdom.2 rfl

/-- For a real canonical interval whose right endpoint is not final,
the original normalized SEMO transition probability of its exact right
extension is at most 2/(n*|P|). -/
theorem canonicalLOTZInterval_upper_extension_mass_le_two_div
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < n) :
    semoTotalTransition lotz (canonicalLOTZInterval n lo hi)
      (canonicalLOTZInterval n lo (hi + 1)) ≤
        2 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) := by
  classical
  let population := canonicalLOTZInterval n lo hi
  have hn : 0 < n := by omega
  have hpop : population.Nonempty := by
    exact ⟨canonicalLOTZ n hi, canonicalLOTZInterval_upper_mem n lo hi hlo⟩
  have hfresh : canonicalLOTZ n (hi + 1) ∉ population :=
    canonicalLOTZInterval_upper_fresh n lo hi hhi
  have hpresent : canonicalLOTZ n (hi + 1) ∈
      canonicalLOTZInterval n lo (hi + 1) :=
    canonicalLOTZInterval_upper_mem n lo (hi + 1) (by omega)
  have hanti : IsArchiveAntichain (populationImage lotz population) :=
    canonicalLOTZInterval_objective_antichain n lo hi (by omega)
  calc
    semoTotalTransition lotz population
        (canonicalLOTZInterval n lo (hi + 1)) =
      semoTransitionWeight lotz population
        (canonicalLOTZInterval n lo (hi + 1)) :=
      semoTotalTransition_valid_row lotz population _ hpop hn
    _ ≤ lotzCanonicalProposalMass population (hi + 1) := by
      unfold lotzCanonicalProposalMass
      rw [Finset.sum_comm]
      exact semoTransitionWeight_le_new_child_proposal
        lotz population _ (canonicalLOTZ n (hi + 1)) hfresh hpresent
    _ ≤ 2 / ((population.card : Real) * (n : Real)) :=
      lotzCanonicalProposalMass_le_two_div (by omega) population hanti hpop hn

/-- Dual exact lower-front extension hazard for the source algorithm. -/
theorem canonicalLOTZInterval_lower_extension_mass_le_two_div
    (n lo hi : Nat) (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi ≤ n) :
    semoTotalTransition lotz (canonicalLOTZInterval n lo hi)
      (canonicalLOTZInterval n (lo - 1) hi) ≤
        2 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) := by
  classical
  let population := canonicalLOTZInterval n lo hi
  have hn : 0 < n := by omega
  have hpop : population.Nonempty := by
    exact ⟨canonicalLOTZ n hi, canonicalLOTZInterval_upper_mem n lo hi hbound⟩
  have hfresh : canonicalLOTZ n (lo - 1) ∉ population :=
    canonicalLOTZInterval_lower_fresh n lo hi hlo hhi
  have hpresent : canonicalLOTZ n (lo - 1) ∈
      canonicalLOTZInterval n (lo - 1) hi :=
    canonicalLOTZInterval_lower_mem n (lo - 1) hi (by omega)
  have hanti : IsArchiveAntichain (populationImage lotz population) :=
    canonicalLOTZInterval_objective_antichain n lo hi hhi
  calc
    semoTotalTransition lotz population
        (canonicalLOTZInterval n (lo - 1) hi) =
      semoTransitionWeight lotz population
        (canonicalLOTZInterval n (lo - 1) hi) :=
      semoTotalTransition_valid_row lotz population _ hpop hn
    _ ≤ lotzCanonicalProposalMass population (lo - 1) := by
      unfold lotzCanonicalProposalMass
      rw [Finset.sum_comm]
      exact semoTransitionWeight_le_new_child_proposal
        lotz population _ (canonicalLOTZ n (lo - 1)) hfresh hpresent
    _ ≤ 2 / ((population.card : Real) * (n : Real)) :=
      lotzCanonicalProposalMass_le_two_div (by omega) population hanti hpop hn

/-- In a two-sided genuine interval state, the *sum of all possible growing
transition rows* is at most 4/(n*|P|). Proof114 interval closure excludes
any other growth shape. Hence a nonsharp but sufficient cubic-runtime hazard
is now reduced to an actual stopped-chain residence-time argument. -/
theorem canonicalLOTZInterval_two_sided_expansion_mass_le_four_div
    (n lo hi : Nat) (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi < n) :
    semoTotalTransition lotz (canonicalLOTZInterval n lo hi)
        (canonicalLOTZInterval n (lo - 1) hi) +
      semoTotalTransition lotz (canonicalLOTZInterval n lo hi)
        (canonicalLOTZInterval n lo (hi + 1)) ≤
      4 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) := by
  calc
    _ ≤ 2 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) +
        2 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) :=
      add_le_add
        (canonicalLOTZInterval_lower_extension_mass_le_two_div
          n lo hi hlo hbound (by omega))
        (canonicalLOTZInterval_upper_extension_mass_le_two_div
          n lo hi hbound hhi)
    _ = 4 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) := by
      ring

end ECRuntimeMOCO
