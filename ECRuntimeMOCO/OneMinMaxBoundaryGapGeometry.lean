import ECRuntimeMOCO.OneMinMaxOccupancyDrift

/-!
# M3 / Proof 57: missing-level boundary geometry (critical-path candidate)

Pass A. Let `s` be a nonempty subset of {0,...,n}, and let `a` be its
least element. The lower boundary at `a` contributes `a` mutation
coordinates (exactly all missing levels below `a`). If there is no missing
weight in [a,n], this completes the estimate.

Otherwise let `b` be the first missing weight in [a,n]. Then every weight
in [a,b) is present, so |s| >= b-a. The upward boundary at `b-1` contributes
n-(b-1) = n+1-b choices; alongside the lower boundary at `a` this is at
least n+1-(b-a) >= n+1-|s|. This argument uses *only* two boundary
contributions and holds for arbitrarily disconnected represented sets,
with no interval-closure hypothesis. The weights are the true numbers of
one-bit mutation coordinates, not proxy fitness-level probabilities.

Pass B. Use Mathlib's `Finset.min'`, `Nat.card_Icc`, `Nat.card_Ico`,
`Finset.card_le_card`, and `Finset.single_le_sum` and arithmetic `omega`.
This is not promoted before the user's independent compiler, exact type,
and transitive axiom gates pass. No admitted assumptions or new axioms.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- For any nonempty represented subset of `0,...,n`, the sum of the
true upward and downward boundary-coordinate multiplicities is at least
its number of missing levels. No contiguity of the represented set is
assumed. This is the finite geometry needed for the OneMinMax harmonic
runtime argument. -/
theorem finiteWeights_boundaryMultiplicities_ge_missing
    (n : Nat) (s : Finset Nat) (hs : s.Nonempty)
    (hsub : s ⊆ Finset.range (n + 1)) :
    n + 1 - s.card ≤
      (∑ k ∈ s, if k + 1 ∉ s then n - k else 0) +
      (∑ k ∈ s, if k - 1 ∉ s then k else 0) := by
  classical
  let a : Nat := s.min' hs
  have ha : a ∈ s := Finset.min'_mem s hs
  have han : a ≤ n := by
    have h := hsub ha
    exact Nat.le_of_lt_succ (Finset.mem_range.mp h)
  have hdown : a ≤ ∑ k ∈ s, if k - 1 ∉ s then k else 0 := by
    have hself : a ≤ (if a - 1 ∉ s then a else 0) := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · have hpred : a - 1 ∉ s := by
          intro hp
          have hle : a ≤ a - 1 := Finset.min'_le s (a - 1) hp
          omega
        simp [hpred]
    exact hself.trans (Finset.single_le_sum (s := s)
      (f := fun k : Nat => if k - 1 ∉ s then k else 0)
      (by intro k hk; exact Nat.zero_le _) ha)
  let gaps : Finset Nat := (Finset.Icc a n).filter (fun j => j ∉ s)
  by_cases hg : gaps.Nonempty
  · let b : Nat := gaps.min' hg
    have hbmem : b ∈ gaps := Finset.min'_mem gaps hg
    have hbdata : b ∈ Finset.Icc a n ∧ b ∉ s :=
      Finset.mem_filter.mp hbmem
    have hab : a < b := by
      have hlow := (Finset.mem_Icc.mp hbdata.1).1
      have hne : b ≠ a := by
        intro heq
        exact hbdata.2 (heq ▸ ha)
      omega
    have hbn : b ≤ n := (Finset.mem_Icc.mp hbdata.1).2
    have hinterval : Finset.Ico a b ⊆ s := by
      intro j hj
      have hjrange := Finset.mem_Ico.mp hj
      by_contra hjnot
      have hjgaps : j ∈ gaps := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hjrange.1, by omega⟩, hjnot⟩
      have hble : b ≤ j := Finset.min'_le gaps j hjgaps
      omega
    have hcard : b - a ≤ s.card := by
      have h := Finset.card_le_card hinterval
      simpa using h
    have hprev : b - 1 ∈ s := by
      apply hinterval
      exact Finset.mem_Ico.mpr (by omega)
    have hmissingPrev : b - 1 + 1 ∉ s := by
      have hprevEq : b - 1 + 1 = b := by omega
      simpa [hprevEq] using hbdata.2
    have hupper : n - (b - 1) ≤
        ∑ k ∈ s, if k + 1 ∉ s then n - k else 0 := by
      have hself : (if b - 1 + 1 ∉ s then n - (b - 1) else 0) =
          n - (b - 1) := by simp [hmissingPrev]
      rw [← hself]
      exact Finset.single_le_sum (s := s)
        (f := fun k : Nat => if k + 1 ∉ s then n - k else 0)
        (by intro k hk; exact Nat.zero_le _) hprev
    omega
  · have hfull : Finset.Icc a n ⊆ s := by
      intro j hj
      by_contra hnot
      have hjgaps : j ∈ gaps := Finset.mem_filter.mpr ⟨hj, hnot⟩
      exact hg ⟨j, hjgaps⟩
    have hcard : n + 1 - a ≤ s.card := by
      have h := Finset.card_le_card hfull
      simpa using h
    omega

end ECRuntimeMOCO
