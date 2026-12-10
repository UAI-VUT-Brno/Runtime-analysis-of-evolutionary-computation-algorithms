import ECRuntimeMOCO.LOTZCanonicalBidirectional
import ECRuntimeMOCO.OneMinMaxTransitionProbability

/-!
# M2, Stage 512: Pareto-incomparability and accepted LOTZ front extension

Previously verified one-bit edges now imply *accepted* extensions of a
population whose current genotypes are all canonical LOTZ representatives.
The parent is sampled under the actual uniform-SEMO transition law.
The invariant that arbitrary SEMO trajectories reach and stay in this class
and the expected runtime are still open.
-/

namespace ECRuntimeMOCO

/-- No two different canonical LOTZ front levels weakly dominate each other. -/
theorem canonicalLOTZ_weakDominates_iff (n k l : Nat)
    (hk : k ≤ n) (hl : l ≤ n) :
    weakDominates (lotz (canonicalLOTZ n k))
      (lotz (canonicalLOTZ n l)) ↔ k = l := by
  rw [lotz_canonicalLOTZ n k hk, lotz_canonicalLOTZ n l hl]
  constructor
  · intro h
    rcases h with ⟨hfirst, hsecond⟩
    dsimp at hfirst hsecond
    omega
  · intro heq
    subst l
    exact ⟨le_refl _, le_refl _⟩

/-- A new canonical LOTZ point is nondominated by all genotypes of a
population consisting exclusively of canonical LOTZ genotypes. -/
theorem canonicalLOTZ_fresh_not_dominated {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k ≤ n)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n k ∉ population) :
    ¬ ∃ parent ∈ population,
      weakDominates (lotz parent) (lotz (canonicalLOTZ n k)) := by
  rintro ⟨parent, hp, hdom⟩
  obtain ⟨j, hj, hparent⟩ := hcanonical parent hp
  subst parent
  have heq : j = k :=
    (canonicalLOTZ_weakDominates_iff n j k hj hk).mp hdom
  subst j
  exact hfresh hp

/-- SEMO accepts a new canonical genotype when the current population
contains only other canonical front genotypes. -/
theorem canonicalLOTZ_fresh_accepted {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k ≤ n)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n k ∉ population) :
    canonicalLOTZ n k ∈
      semoSelect lotz population (canonicalLOTZ n k) := by
  exact lotzPopulation_accepts_undominated population (canonicalLOTZ n k)
    (canonicalLOTZ_fresh_not_dominated population k hk hcanonical hfresh)

/-- For a canonical archive with a missing upper neighbor, the uniform SEMO
law assigns at least one parent-bit-choice mass to an accepted extension. -/
theorem canonicalLOTZ_upper_extension_transition_lower {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (k : Nat)
    (hk : k < n)
    (hparent : canonicalLOTZ n k ∈ population)
    (hcanonical : ∀ parent ∈ population,
      ∃ j : Nat, j ≤ n ∧ parent = canonicalLOTZ n j)
    (hfresh : canonicalLOTZ n (k + 1) ∉ population) :
    ∃ next : Finset (ECRuntime.BitString n),
      canonicalLOTZ n (k + 1) ∈ next ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next := by
  let choice : SEMOChoice population :=
    ⟨canonicalLOTZ n k, hparent, ⟨k, hk⟩⟩
  refine ⟨semoSelect lotz population (canonicalLOTZ n (k + 1)), ?_, ?_⟩
  · exact canonicalLOTZ_fresh_accepted population (k + 1)
      (Nat.succ_le_of_lt hk) hcanonical hfresh
  · have hchoice : oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n (k + 1) := by
      simpa [choice] using canonicalLOTZ_flip_upper n k hk
    rw [← hchoice]
    exact semoTransitionWeight_ge_prescribed_choice lotz population choice

end ECRuntimeMOCO
