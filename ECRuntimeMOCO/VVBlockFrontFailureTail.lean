import ECRuntimeMOCO.VVBlockSurvivalPermanentRecovery
import ECRuntimeMOCO.VVFiniteFrontActualFailureBound

/-!
# M1 / Stage 631: finite-front quantitative block failure bound

The previous block-survival theorem controls each front point separately.
This combines all such bounds under the *same actual path law*. Finite
union bounds need no independence, nor equal visitation times. The missing
source-specific step remains the Markov block-restart survival inequality.
-/

open MeasureTheory

namespace ECRuntimeMOCO

/-- Finite union bound for a common arbitrary endpoint and a uniform
per-front-point failure mass, without any independence assumption. -/
theorem vv_front_nonvisit_le_pointwise_mass
    (front : Finset (Nat × Nat)) (N : Nat)
    (pathLaw : Measure (Nat → Nat × Nat)) (r : ENNReal)
    (hpoint : ∀ v ∈ front,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ N → path s ≠ v} ≤ r) :
    pathLaw {path : Nat → Nat × Nat |
      ∃ v, v ∈ front ∧ ∀ s : Nat, s ≤ N → path s ≠ v} ≤
      (front.card : ENNReal) * r := by
  classical
  induction front using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hhead := hpoint a (Finset.mem_insert_self a s)
      have htail : ∀ v ∈ s,
          pathLaw {path : Nat → Nat × Nat |
            ∀ u : Nat, u ≤ N → path u ≠ v} ≤ r := by
        intro v hv
        exact hpoint v (Finset.mem_insert_of_mem hv)
      have hset :
          {path : Nat → Nat × Nat |
            ∃ v, v ∈ insert a s ∧
              ∀ u : Nat, u ≤ N → path u ≠ v} =
          {path : Nat → Nat × Nat |
            ∀ u : Nat, u ≤ N → path u ≠ a} ∪
          {path : Nat → Nat × Nat |
            ∃ v, v ∈ s ∧
              ∀ u : Nat, u ≤ N → path u ≠ v} := by
        ext path
        simp only [Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert]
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
              ∀ u : Nat, u ≤ N → path u ≠ a} +
            pathLaw {path : Nat → Nat × Nat |
              ∃ v, v ∈ s ∧
                ∀ u : Nat, u ≤ N → path u ≠ v} :=
          measure_union_le _ _
        _ ≤ r + (s.card : ENNReal) * r :=
          add_le_add hhead (ih htail)
        _ = ((insert a s).card : ENNReal) * r := by
          rw [Finset.card_insert_of_notMem ha]
          push_cast
          ring


/-- Block nonvisit contraction for each point yields an exponential
failure bound for the entire finite front under one common path law. -/
theorem vv_block_front_nonvisit_le
    (front : Finset (Nat × Nat))
    (pathLaw : Measure (Nat → Nat × Nat))
    (block : Nat) (q : ENNReal)
    (hstart : ∀ v ∈ front,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * 0 → path s ≠ v} ≤ 1)
    (hstep : ∀ v ∈ front, ∀ t : Nat,
      pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * (t + 1) → path s ≠ v} ≤
      q * pathLaw {path : Nat → Nat × Nat |
        ∀ s : Nat, s ≤ block * t → path s ≠ v})
    (t : Nat) :
    pathLaw {path : Nat → Nat × Nat |
      ∃ v, v ∈ front ∧ ∀ s : Nat, s ≤ block * t → path s ≠ v} ≤
      (front.card : ENNReal) * q ^ t := by
  apply vv_front_nonvisit_le_pointwise_mass front (block * t) pathLaw (q ^ t)
  intro v hv
  exact vv_block_avoid_mass_le_geometric
    v pathLaw block q (hstart v hv) (hstep v hv) t

end ECRuntimeMOCO
