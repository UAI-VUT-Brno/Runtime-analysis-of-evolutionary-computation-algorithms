import ECRuntimeMOCO.LOTZMaxLeadingAccessBridge
import ECRuntimeMOCO.LOTZEndpointPopulation
import Mathlib.Data.Finset.Max

/-!
# M2 / Proof 45: a genuine progress choice in EVERY nonterminal population

Pass 1 — mathematical proof:
Every nonempty finite population has a resident maximizing LeadingOnes
(`Finset.exists_max_image`). If the population has no all-one string, this
maximum is strictly below n, so its first zero has a legal coordinate. The
prescribed one-bit mutation strictly raises LeadingOnes above every resident;
therefore no existing resident weakly dominates the child. Existing certified
SEMO choice-mass and acceptance lemmas provide the exact uniform parent/bit
probability for a transition whose new population contains that child.
This requires NO seeded/canonical population premise and NO independence.

Pass 2 — Lean:
Use Mathlib's finite argmax, the certified `leadingOnes_eq_dim_iff`,
and `lotz_maxLeading_boundary_flip_transition`. This is a paper-local
candidate, not a full runtime or almost-sure hitting theorem. It must pass
HPC build, exact-type regression checks, and transitive axiom audit.
-/

namespace ECRuntimeMOCO

/-- Any nonempty LOTZ SEMO population missing the terminal canonical point
has a legal parent-bit choice that strictly increases its maximal
LeadingOnes level with its full actual uniform choice mass. -/
theorem lotz_unseeded_maximal_progress_choice {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty)
    (hnotfinal : ECRuntime.allOnes n ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      (∃ child ∈ next, ∀ old ∈ population,
        ECRuntime.leadingOnes old < ECRuntime.leadingOnes child) ∧
      (1 / ((population.card : Real) * (n : Real)) : Real) ≤
        semoTransitionWeight lotz population next := by
  classical
  obtain ⟨parent, hp, hmax⟩ :=
    Finset.exists_max_image population ECRuntime.leadingOnes hpop
  have hbelow : ECRuntime.leadingOnes parent < n := by
    have hle := ECRuntime.leadingOnes_le parent
    have hne : ECRuntime.leadingOnes parent ≠ n := by
      intro heq
      have hone : parent = ECRuntime.allOnes n :=
        (ECRuntime.leadingOnes_eq_dim_iff parent).mp heq
      exact hnotfinal (hone ▸ hp)
    omega
  let index : Fin n := ⟨ECRuntime.leadingOnes parent, hbelow⟩
  obtain ⟨next, hchild, hmass⟩ :=
    lotz_maxLeading_boundary_flip_transition
      population parent hp index (by rfl) hmax
  refine ⟨next, ⟨oneBitOffspring parent index, hchild, ?_⟩, hmass⟩
  intro old hold
  have hstrict : ECRuntime.leadingOnes parent <
      ECRuntime.leadingOnes (oneBitOffspring parent index) := by
    rw [lotz_oneBitOffspring_eq_coordinateFlip]
    exact ECRuntime.leadingOnes_coordinateFlip_gt_of_eq parent index (by rfl)
  exact lt_of_le_of_lt (hmax old hold) hstrict

end ECRuntimeMOCO
