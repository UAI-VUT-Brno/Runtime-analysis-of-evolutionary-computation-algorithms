import ECRuntimeMOCO.LOTZFirstCanonicalOneFlipAccess
import ECRuntime.LeadingOnesSymmetry

/-!
# M2 / Critical path: maximal LeadingOnes escape from unseeded populations

Pass 1 (mathematical): If a one-bit mutation increases LeadingOnes beyond
all residents, no resident can weakly dominate its LOTZ objective vector.
The child is therefore accepted under the actual SEMO environmental selector,
and the selected successor has at least the probability of the prescribed
parent-coordinate choice. The structural existence of such an improving bit
choice in every unseeded population is a separate, explicitly open step.

Pass 2 (Lean): Reuse `lotzPopulation_accepts_undominated` and
`semoTransitionWeight_ge_prescribed_choice`. No independent-sampling model,
new axiom, or assumption of canonical-interval closure is introduced.
Compiler-pending candidate: not part of the promoted facade.
-/

namespace ECRuntimeMOCO

/-- A child whose LeadingOnes value strictly exceeds all existing values
cannot be weakly dominated by a member of the original population. -/
theorem lotz_accepts_strict_new_leading_max {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n)
    (hmax : forall parent, parent ∈ population →
      ECRuntime.leadingOnes parent < ECRuntime.leadingOnes child) :
    child ∈ semoSelect lotz population child := by
  apply lotzPopulation_accepts_undominated
  rintro ⟨parent, hp, hweak⟩
  have hleft : ECRuntime.leadingOnes child ≤ ECRuntime.leadingOnes parent :=
    hweak.1
  exact (Nat.not_lt_of_ge hleft) (hmax parent hp)

/-- If an available parent admits a flip creating an entirely new maximal
LeadingOnes level, that mutation is accepted and carries its full legal
parent-coordinate selection mass in the *actual* SEMO transition matrix. -/
theorem lotz_strict_new_leading_max_transition {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) (hp : parent ∈ population)
    (index : Fin n)
    (hmax : forall resident, resident ∈ population →
      ECRuntime.leadingOnes resident <
        ECRuntime.leadingOnes (oneBitOffspring parent index)) :
    ∃ next : Finset (ECRuntime.BitString n),
      oneBitOffspring parent index ∈ next ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next := by
  let child := oneBitOffspring parent index
  let choice : SEMOChoice population := ⟨parent, hp, index⟩
  refine ⟨semoSelect lotz population child, ?_, ?_⟩
  · exact lotz_accepts_strict_new_leading_max population child hmax
  · change 1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population
          (semoSelect lotz population
            (oneBitOffspring choice.parent choice.flip_index))
    exact semoTransitionWeight_ge_prescribed_choice lotz population choice

/-- The one-bit SEMO mutation is precisely the established LeadingOnes
coordinate flip; this lets us reuse the existing strict-boundary theorem. -/
theorem lotz_oneBitOffspring_eq_coordinateFlip {n : Nat}
    (parent : ECRuntime.BitString n) (index : Fin n) :
    oneBitOffspring parent index =
      ECRuntime.leadingOnesCoordinateFlip index parent := by
  funext j
  by_cases hj : j = index
  · subst j
    simp [oneBitOffspring, ECRuntime.leadingOnesCoordinateFlip]
  · simp [oneBitOffspring, ECRuntime.leadingOnesCoordinateFlip, hj]

/-- If a resident attains the largest LeadingOnes value in the population
and that value is below n, flipping its *first zero* creates a new strictly
larger LeadingOnes value. That prescribed SEMO choice is always accepted.
This discharges the local deterministic part of the unseeded progress step. -/
theorem lotz_maxLeading_boundary_flip_transition {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n) (hp : parent ∈ population)
    (index : Fin n)
    (hlevel : ECRuntime.leadingOnes parent = index.val)
    (hmax : forall resident, resident ∈ population →
      ECRuntime.leadingOnes resident ≤ ECRuntime.leadingOnes parent) :
    ∃ next : Finset (ECRuntime.BitString n),
      oneBitOffspring parent index ∈ next ∧
      1 / ((population.card : Real) * (n : Real)) ≤
        semoTransitionWeight lotz population next := by
  have hstrict : ECRuntime.leadingOnes parent <
      ECRuntime.leadingOnes (oneBitOffspring parent index) := by
    rw [lotz_oneBitOffspring_eq_coordinateFlip]
    have h := ECRuntime.leadingOnes_coordinateFlip_gt_of_eq
      parent index hlevel
    omega
  apply lotz_strict_new_leading_max_transition population parent hp index
  intro resident hr
  exact lt_of_le_of_lt (hmax resident hr) hstrict

end ECRuntimeMOCO
