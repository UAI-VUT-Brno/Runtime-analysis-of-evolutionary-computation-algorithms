import ECRuntimeMOCO.OneMinMaxIntervalInvariant
import ECRuntimeMOCO.OneMinMaxBoundaryOccupancyFormula

/-!
# M3 / Proof 65: exact interval endpoint boundary numerator

Pass A. For a contiguous represented weight interval `[lo, hi]` the only
possible upward missing-neighbor mutations are from weight `hi`, with
`n-hi` zero coordinates. The only possible downward missing-neighbor
mutations are from weight `lo`, with `lo` one coordinates. Thus the
complete missing-neighbor *numerator* is `n-hi+lo`, which equals the
number of missing objective levels. This is the first combinatorial
converse to the verified general lower boundary inequality and is
necessary for a matching expected-runtime lower bound under genuine SEMO.

Pass B. Reuse Mathlib `Finset.sum_eq_single`, interval membership and
`omega`. No artificial transition kernel or proxy state is introduced.
Proof 65 failed because `sum_eq_single` was applied before normalizing its
conditional endpoint value. Proof 66 uses explicit `calc` bridges while
preserving all approved statements. Transitive axiom verification is pending. The exact expansion-mass
candidate and conditional waiting-time sum remain separately pending.
-/

namespace ECRuntimeMOCO

open scoped BigOperators

/-- For an occupied interval, every upward missing-neighbor coordinate
comes from its highest represented weight. -/
theorem oneMinMax_interval_upward_boundary_sum (n lo hi : Nat)
    (hlohi : lo ≤ hi) (_hhin : hi ≤ n) :
    (Finset.Icc lo hi).sum (fun k =>
      if k + 1 ∉ Finset.Icc lo hi then n - k else 0) = n - hi := by
  classical
  have hnot : hi + 1 ∉ Finset.Icc lo hi := by
    intro hh
    have hbound := (Finset.mem_Icc.mp hh).2
    omega
  calc
    (Finset.Icc lo hi).sum (fun k =>
        if k + 1 ∉ Finset.Icc lo hi then n - k else 0) =
      (if hi + 1 ∉ Finset.Icc lo hi then n - hi else 0) := by
        apply Finset.sum_eq_single hi
        · intro k hk hne
          have hk' := Finset.mem_Icc.mp hk
          have hnext : k + 1 ∈ Finset.Icc lo hi :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          simp [hnext]
        · intro hnotmem
          exact False.elim (hnotmem (Finset.mem_Icc.mpr ⟨hlohi, le_refl hi⟩))
    _ = n - hi := by simp [hnot]

/-- For an occupied interval, every downward missing-neighbor coordinate
comes from its lowest represented weight. At zero its contribution is zero. -/
theorem oneMinMax_interval_downward_boundary_sum (lo hi : Nat)
    (hlohi : lo ≤ hi) :
    (Finset.Icc lo hi).sum (fun k =>
      if k - 1 ∉ Finset.Icc lo hi then k else 0) = lo := by
  classical
  have hend : (if lo - 1 ∉ Finset.Icc lo hi then lo else 0) = lo := by
    by_cases hprev : lo - 1 ∈ Finset.Icc lo hi
    · have hzero : lo = 0 := by
        have hm := (Finset.mem_Icc.mp hprev).1
        omega
      simp [hzero]
    · simp [hprev]
  calc
    (Finset.Icc lo hi).sum (fun k =>
        if k - 1 ∉ Finset.Icc lo hi then k else 0) =
      (if lo - 1 ∉ Finset.Icc lo hi then lo else 0) := by
        apply Finset.sum_eq_single lo
        · intro k hk hne
          have hk' := Finset.mem_Icc.mp hk
          have hprev : k - 1 ∈ Finset.Icc lo hi :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          simp [hprev]
        · intro hnotmem
          exact False.elim (hnotmem (Finset.mem_Icc.mpr ⟨le_refl lo, hlohi⟩))
    _ = lo := hend

/-- The exact mutation-coordinate numerator of any nonempty occupied
interval is the number of objective levels missing from that interval. -/
theorem oneMinMax_interval_boundary_numerator (n lo hi : Nat)
    (hlohi : lo ≤ hi) (hhin : hi ≤ n) :
    (Finset.Icc lo hi).sum (fun k =>
      if k + 1 ∉ Finset.Icc lo hi then n - k else 0) +
    (Finset.Icc lo hi).sum (fun k =>
      if k - 1 ∉ Finset.Icc lo hi then k else 0) =
    n + 1 - (Finset.Icc lo hi).card := by
  rw [oneMinMax_interval_upward_boundary_sum n lo hi hlohi hhin,
    oneMinMax_interval_downward_boundary_sum lo hi hlohi]
  rw [Nat.card_Icc]
  omega

end ECRuntimeMOCO
