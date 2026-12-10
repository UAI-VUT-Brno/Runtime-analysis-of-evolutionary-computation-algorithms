import ECRuntimeMOCO.OneMinMaxSourceTotalStochastic

/-!
M3-B6y — source-algorithm nonempty-state closure, Pass A and Pass B.

The published Algorithm 1 accepts a nonempty source archive and retains at
least the generated child even when a tied representative is removed. The
source stochastic matrix has no positive-mass transition from a nonempty
archive to an empty archive, including its explicit zero-dimension fallback.
This closes a genuine state-support hypothesis needed to iterate the already
certified source observed-row lumpability over finite source trajectories.
It does NOT itself assert the all-time source/model observed-path equivalence.

The proof reuses source strict-selection normalization, source transition
support, and Mathlib finite-sum zero lemmas. Owner-HPC source compilation,
exact theorem types and transitive axiom audit are required before promotion.
-/

namespace ECRuntimeMOCO

/-- The literal tie-replacing source selector never returns an empty archive,
including when the source removed an objective-equal incumbent. -/
theorem oneMinMaxSourceStrictSelect_nonempty {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (child : ECRuntime.BitString n) :
    (oneMinMaxSourceStrictSelect population child).Nonempty := by
  classical
  rw [oneMinMaxSourceStrictSelect_eq_filter_insert]
  exact ⟨child, Finset.mem_insert_self child _⟩

/-- Every nonzero genuine source genotype transition has a nonempty
successor. Unlike a separate proxy process, this uses the literal
strict-rejection/weak-removal Algorithm 1 selection law. -/
theorem oneMinMaxSourceTransitionWeight_nonempty_successor {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hweight : oneMinMaxSourceTransitionWeight population next ≠ 0) :
    next.Nonempty := by
  classical
  by_contra hnext
  have hzero : oneMinMaxSourceTransitionWeight population next = 0 := by
    unfold oneMinMaxSourceTransitionWeight
    apply Finset.sum_eq_zero
    intro parent hp
    apply Finset.sum_eq_zero
    intro i hi
    have hneq : oneMinMaxSourceStrictSelect population
        (oneBitOffspring parent i) ≠ next := by
      intro heq
      apply hnext
      rw [← heq]
      exact oneMinMaxSourceStrictSelect_nonempty population
        (oneBitOffspring parent i)
    simp [hneq]
  exact hweight hzero

/-- Nonempty-source-archive preservation for the actual TOTAL source
transition matrix, including its degenerate self-loop rows. -/
theorem oneMinMaxSourceTotalTransition_preserves_nonempty {n : Nat}
    (population next : Finset (ECRuntime.BitString n))
    (hpop : population.Nonempty)
    (hweight : oneMinMaxSourceTotalTransition population next ≠ 0) :
    next.Nonempty := by
  classical
  by_cases hvalid : population.Nonempty ∧ 0 < n
  · have hraw : oneMinMaxSourceTransitionWeight population next ≠ 0 := by
      simpa [oneMinMaxSourceTotalTransition, hvalid] using hweight
    exact oneMinMaxSourceTransitionWeight_nonempty_successor population next hraw
  · have hsame : next = population := by
      by_contra hne
      apply hweight
      simp [oneMinMaxSourceTotalTransition, hvalid, hne]
    simpa only [hsame] using hpop

end ECRuntimeMOCO
