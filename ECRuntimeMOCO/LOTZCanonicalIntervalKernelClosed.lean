import ECRuntimeMOCO.LOTZCanonicalIntervalStepClosure
import ECRuntimeMOCO.OneMinMaxConcreteDrift

/-!
# M2-B5j — positive-support closure of the actual SEMO LOTZ kernel

Pass A. The genuine finite stochastic SEMO transition chooses a stored
parent uniformly and flips one uniformly sampled coordinate. On a nonempty
canonical interval, every nonzero successor is therefore realized by a
legal parent/coordinate choice (certified semoTransitionWeight_has_choice).
Proof 113's interval step theorem exhausts *all* such choices: rejection,
left extension, or right extension. Transfer the deterministic closure to
positive support of the normalized actual transition matrix. No assumption
that proposed offspring are canonical is introduced, and rejected proposals
remain included as self loops.

Pass B. Reuse the exact original SEMO matrix valid-row identity and the
candidate M2-B5i all-choice interval theorem; do not define a new kernel.
This proves ONE-STEP forward closure of an interval. First-Pareto entrance,
all-time reachable-state closure, and the source Lemma 2 lower runtime bound
are further mathematical obligations. Unverified until owner HPC gates pass.
-/

namespace ECRuntimeMOCO

/-- Every genuine positive-probability next population of a nonempty
canonical LOTZ interval is itself the same interval or its immediate left
or right extension. This includes rejected noncanonical mutations. -/
theorem canonicalLOTZInterval_actual_positive_successor_closed
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n)
    (next : Finset (ECRuntime.BitString n))
    (hweight : semoTotalTransition lotz
       (canonicalLOTZInterval n lo hi) next ≠ 0) :
    next = canonicalLOTZInterval n lo hi ∨
    (0 < lo ∧ next = canonicalLOTZInterval n (lo - 1) hi) ∨
    (hi < n ∧ next = canonicalLOTZInterval n lo (hi + 1)) := by
  classical
  have hpop : (canonicalLOTZInterval n lo hi).Nonempty := by
    refine ⟨canonicalLOTZ n lo, ?_⟩
    unfold canonicalLOTZInterval
    exact Finset.mem_image.mpr
      ⟨lo, Finset.mem_Icc.mpr ⟨le_rfl, hlo⟩, rfl⟩
  have hraw : semoTransitionWeight lotz
      (canonicalLOTZInterval n lo hi) next ≠ 0 := by
    simpa only [semoTotalTransition_valid_row lotz
      (canonicalLOTZInterval n lo hi) next hpop hn] using hweight
  obtain ⟨parent, hp, index, hnext⟩ :=
    semoTransitionWeight_has_choice lotz
      (canonicalLOTZInterval n lo hi) next hraw
  let choice : SEMOChoice (canonicalLOTZInterval n lo hi) :=
    ⟨parent, hp, index⟩
  have hstep := canonicalLOTZInterval_all_choices_closed n lo hi hlo hhi choice
  dsimp only [semoStep, choice] at hstep
  rw [hnext] at hstep
  exact hstep

/-- The genuine SEMO matrix puts exactly zero probability on any state
outside the three actual interval successor shapes. -/
theorem canonicalLOTZInterval_bad_successor_mass_zero
    (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (hn : 0 < n)
    (next : Finset (ECRuntime.BitString n))
    (hbad : ¬ (next = canonicalLOTZInterval n lo hi ∨
      (0 < lo ∧ next = canonicalLOTZInterval n (lo - 1) hi) ∨
      (hi < n ∧ next = canonicalLOTZInterval n lo (hi + 1)))) :
    semoTotalTransition lotz
      (canonicalLOTZInterval n lo hi) next = 0 := by
  by_contra hweight
  exact hbad (canonicalLOTZInterval_actual_positive_successor_closed
    n lo hi hlo hhi hn next hweight)

end ECRuntimeMOCO
