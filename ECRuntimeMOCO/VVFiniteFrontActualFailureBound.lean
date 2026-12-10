import ECRuntimeMOCO.VVBoundedPrefixCompletion
import ECRuntimeMOCO.VVCommonAlmostSureHorizon

/-!
# M1 / Stage 611: quantitative failure event of the actual VV archive

A pointwise tail estimate is enough for a finite-front union bound, with
no independence assumption. The deterministic VV certificate then transfers
this bound to failure of exact archive completion by a fixed horizon.
Paths that leave the feasible set are charged separately: their probability
is never silently assumed zero.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- A finite union of individual non-visit events obeys an explicit
union bound, without requiring independent observations or aperiodicity. -/
theorem finiteFront_nonvisit_probability_le
    (front : Finset (Nat × Nat)) (N : Nat)
    (pathLaw : Measure (Nat → Nat × Nat)) (q : ENNReal)
    (hpoint : ∀ v, v ∈ front →
      pathLaw {path : Nat → Nat × Nat |
        ∀ t : Nat, t ≤ N → path t ≠ v} ≤ q ^ N) :
    pathLaw {path : Nat → Nat × Nat |
      ∃ v, v ∈ front ∧ ∀ t : Nat, t ≤ N → path t ≠ v} ≤
      (front.card : ENNReal) * q ^ N := by
  classical
  induction front using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hhead := hpoint a (Finset.mem_insert_self a s)
      have htail : ∀ v, v ∈ s →
          pathLaw {path : Nat → Nat × Nat |
            ∀ t : Nat, t ≤ N → path t ≠ v} ≤ q ^ N := by
        intro v hv
        exact hpoint v (Finset.mem_insert_of_mem hv)
      have hset :
          {path : Nat → Nat × Nat |
            ∃ v, v ∈ insert a s ∧ ∀ t : Nat, t ≤ N → path t ≠ v} =
          {path : Nat → Nat × Nat |
            ∀ t : Nat, t ≤ N → path t ≠ a} ∪
          {path : Nat → Nat × Nat |
            ∃ v, v ∈ s ∧ ∀ t : Nat, t ≤ N → path t ≠ v} := by
        ext path
        simp only [Set.mem_setOf_eq, Set.mem_union,
          Finset.mem_insert]
        constructor
        · rintro ⟨v, hv, hmiss⟩
          rcases hv with rfl | hv
          · exact Or.inl hmiss
          · exact Or.inr ⟨v, hv, hmiss⟩
        · rintro (hmiss | ⟨v, hv, hmiss⟩)
          · exact ⟨a, Or.inl rfl, hmiss⟩
          · exact ⟨v, Or.inr hv, hmiss⟩
      rw [hset]
      calc
        pathLaw (_ ∪ _) ≤
            pathLaw {path : Nat → Nat × Nat |
              ∀ t : Nat, t ≤ N → path t ≠ a} +
            pathLaw {path : Nat → Nat × Nat |
              ∃ v, v ∈ s ∧ ∀ t : Nat, t ≤ N → path t ≠ v} :=
          measure_union_le _ _
        _ ≤ q ^ N + (s.card : ENNReal) * q ^ N :=
          add_le_add hhead (ih htail)
        _ = ((insert a s).card : ENNReal) * q ^ N := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring

/-- Archive non-completion is bounded by the probability of an infeasible
observation plus the sum of the individual front-point miss tails. This
inequality is about the *actual* `vvRun`, not an abstract success proxy. -/
theorem vvRun_actual_failure_le_finite_front_tails
    (feasible front start : Finset (Nat × Nat))
    (N : Nat) (pathLaw : Measure (Nat → Nat × Nat)) (q : ENNReal)
    (hstart : start ⊆ feasible)
    (hanti : IsArchiveAntichain start)
    (hpareto : ∀ a, a ∈ front → ∀ b, b ∈ feasible →
      ¬ strictDominates b a)
    (hmax : ∀ a, a ∈ feasible → a ∉ front →
      ∃ b, b ∈ front ∧ strictDominates b a)
    (hpoint : ∀ v, v ∈ front →
      pathLaw {path : Nat → Nat × Nat |
        ∀ t : Nat, t ≤ N → path t ≠ v} ≤ q ^ N) :
    pathLaw {path : Nat → Nat × Nat |
      vvRun start ((List.range (N + 1)).map
        (fun t => ({path t} : Finset (Nat × Nat)))) ≠ front} ≤
      pathLaw {path : Nat → Nat × Nat |
        ∃ t : Nat, t ≤ N ∧ path t ∉ feasible} +
      (front.card : ENNReal) * q ^ N := by
  classical
  have hsubset :
      {path : Nat → Nat × Nat |
        vvRun start ((List.range (N + 1)).map
          (fun t => ({path t} : Finset (Nat × Nat)))) ≠ front} ⊆
      {path : Nat → Nat × Nat |
        ∃ t : Nat, t ≤ N ∧ path t ∉ feasible} ∪
      {path : Nat → Nat × Nat |
        ∃ v, v ∈ front ∧ ∀ t : Nat, t ≤ N → path t ≠ v} := by
    intro path hbad
    by_contra hnot
    have hfeasible : ∀ t : Nat, t ≤ N → path t ∈ feasible := by
      intro t ht
      by_contra hfail
      exact hnot (Or.inl ⟨t, ht, hfail⟩)
    have hvisits : ∀ v, v ∈ front →
        ∃ t : Nat, t ≤ N ∧ path t = v := by
      intro v hv
      by_contra hmissing
      have hmiss : ∀ t : Nat, t ≤ N → path t ≠ v := by
        intro t ht heq
        exact hmissing ⟨t, ht, heq⟩
      exact hnot (Or.inr ⟨v, hv, hmiss⟩)
    exact hbad (vvRun_exact_of_bounded_visits
      feasible front start path N hstart hanti
      hfeasible hvisits hpareto hmax)
  calc
    pathLaw _ ≤ pathLaw (_ ∪ _) := measure_mono hsubset
    _ ≤ pathLaw {path : Nat → Nat × Nat |
        ∃ t : Nat, t ≤ N ∧ path t ∉ feasible} +
        pathLaw {path : Nat → Nat × Nat |
          ∃ v, v ∈ front ∧ ∀ t : Nat, t ≤ N → path t ≠ v} :=
      measure_union_le _ _
    _ ≤ pathLaw {path : Nat → Nat × Nat |
        ∃ t : Nat, t ≤ N ∧ path t ∉ feasible} +
        (front.card : ENNReal) * q ^ N :=
      add_le_add (le_refl _)
        (finiteFront_nonvisit_probability_le front N pathLaw q hpoint)

end ECRuntimeMOCO
