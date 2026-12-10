import ECRuntimeMOCO.LOTZIntervalTransitions
import ECRuntimeMOCO.LOTZCanonicalReverseObjectiveGeometry
import ECRuntimeMOCO.LOTZCanonicalProposalNeighbors

/-!
# M2-B5i: source SEMO canonical interval one-step closure (Proof 113 candidate)

Pass A (mathematics). A canonical LOTZ parent is `1^k 0^(n-k)`.
Flipping a position strictly before its last leading one decreases its
first objective without improving the second. Flipping a position strictly
after its first zero decreases its second objective without improving the
first. Both offspring are dominated by the selected parent and therefore
rejected by the *original* genotype-level `semoSelect`.

The remaining two possible flip positions are exactly the last leading one
(k-1) and first zero (k), when those coordinates exist. They yield exactly
the canonical neighbors k-1 and k+1. If already in the current interval,
they are rejected as duplicate objective vectors. Otherwise a neighbor can
be new only at the left or right endpoint. Certified `canonicalLOTZ_fresh_select_eq_insert`
and `canonicalLOTZInterval_{lower,upper}_insert_eq` show that the actual
selection step is then precisely the enlarged interval.

Thus every genuine one-bit choice from a nonempty canonical interval
returns *only* itself or an interval extended by one endpoint. No
canonical-only surrogate mutation kernel or condition on acceptance is
assumed. Combined with the certified pre-Pareto singleton closure, this is
the crucial reachability condition used in Lemma 2 of Laumanns, Thiele and
Zitzler (2004). A process-level first-hit transfer and the waiting-time
lower-bound argument remain separate obligations.

Pass B (Lean). Reuse the already certified LOTZ reverse-objective identities,
exact canonical neighbor flips, source SEMO selection, and interval
insertion equalities. This file is UNVERIFIED until the owner HPC runs the
source build, exact theorem-type checks, and transitive axiom audit.
-/

namespace ECRuntimeMOCO

/-- Every nonboundary one-bit mutation of a canonical LOTZ genotype is
weakly dominated by its actual canonical parent. -/
theorem lotzCanonical_nonboundary_flip_weaklyDominated {n k : Nat}
    (hk : k ≤ n) (i : Fin n)
    (hinterior : i.val + 1 < k ∨ k < i.val) :
    weakDominates (lotz (canonicalLOTZ n k))
      (lotz (oneBitOffspring (canonicalLOTZ n k) i)) := by
  rcases hinterior with hleft | hright
  · rw [lotz_canonicalLOTZ n k hk]
    constructor
    · change (lotz (oneBitOffspring (canonicalLOTZ n k) i)).1 ≤ k
      rw [lotzCanonical_reverse_left_leading hk i (by omega)]
      omega
    · change (lotz (oneBitOffspring (canonicalLOTZ n k) i)).2 ≤ n - k
      rw [lotzCanonical_reverse_left_interior_trailing hk i hleft]
  · rw [lotz_canonicalLOTZ n k hk]
    constructor
    · change (lotz (oneBitOffspring (canonicalLOTZ n k) i)).1 ≤ k
      rw [lotzCanonical_reverse_right_interior_leading hk i hright]
    · change (lotz (oneBitOffspring (canonicalLOTZ n k) i)).2 ≤ n - k
      rw [lotzCanonical_reverse_right_trailing hk i (by omega)]
      have hrev : i.val + i.rev.val + 1 = n := by
        change i.val + (n - (i.val + 1)) + 1 = n
        omega
      omega

/-- For any actual one-bit parent/coordinate choice in a canonical LOTZ
interval, original SEMO environmental selection can only preserve the
interval or extend precisely one of its two ends. This theorem is about
ALL choices, not merely a chosen positive-probability extension. -/
theorem canonicalLOTZInterval_all_choices_closed (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ n)
    (choice : SEMOChoice (canonicalLOTZInterval n lo hi)) :
    semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n lo hi ∨
    (0 < lo ∧
      semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n (lo - 1) hi) ∨
    (hi < n ∧
      semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n lo (hi + 1)) := by
  classical
  have hchoiceImage : choice.parent ∈
      (Finset.Icc lo hi).image (canonicalLOTZ n) := by
    exact choice.parent_mem
  obtain ⟨k, hkinterval, hkparent⟩ := Finset.mem_image.mp hchoiceImage
  have hklo : lo ≤ k := (Finset.mem_Icc.mp hkinterval).1
  have hkhi : k ≤ hi := (Finset.mem_Icc.mp hkinterval).2
  have hkn : k ≤ n := hkhi.trans hhi
  have hparentmem : canonicalLOTZ n k ∈ canonicalLOTZInterval n lo hi := by
    rw [hkparent]
    exact choice.parent_mem
  have hstep (child : ECRuntime.BitString n)
      (hchild : oneBitOffspring choice.parent choice.flip_index = child) :
      semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        semoSelect lotz (canonicalLOTZInterval n lo hi) child := by
    change semoSelect lotz (canonicalLOTZInterval n lo hi)
      (oneBitOffspring choice.parent choice.flip_index) = _
    rw [hchild]
  have hreject (child : ECRuntime.BitString n)
      (hdom : weakDominates (lotz (canonicalLOTZ n k)) (lotz child)) :
      semoSelect lotz (canonicalLOTZInterval n lo hi) child =
        canonicalLOTZInterval n lo hi := by
    have hwitness : ∃ resident ∈ canonicalLOTZInterval n lo hi,
        weakDominates (lotz resident) (lotz child) :=
      ⟨canonicalLOTZ n k, hparentmem, hdom⟩
    simp [semoSelect, hwitness]
  have hduplicate (j : Nat)
      (hj : lo ≤ j ∧ j ≤ hi) :
      semoSelect lotz (canonicalLOTZInterval n lo hi) (canonicalLOTZ n j) =
        canonicalLOTZInterval n lo hi := by
    have hmem : canonicalLOTZ n j ∈ canonicalLOTZInterval n lo hi := by
      unfold canonicalLOTZInterval
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_Icc.mpr hj, rfl⟩
    have hwitness : ∃ resident ∈ canonicalLOTZInterval n lo hi,
        weakDominates (lotz resident) (lotz (canonicalLOTZ n j)) :=
      ⟨canonicalLOTZ n j, hmem, ⟨le_rfl, le_rfl⟩⟩
    simp [semoSelect, hwitness]
  by_cases hleft : choice.flip_index.val + 1 < k
  · left
    have hdom := lotzCanonical_nonboundary_flip_weaklyDominated
      hkn choice.flip_index (Or.inl hleft)
    have hflip : oneBitOffspring choice.parent choice.flip_index =
        oneBitOffspring (canonicalLOTZ n k) choice.flip_index := by
      rw [← hkparent]
    exact (hstep _ hflip).trans (hreject _ hdom)
  by_cases hright : k < choice.flip_index.val
  · left
    have hdom := lotzCanonical_nonboundary_flip_weaklyDominated
      hkn choice.flip_index (Or.inr hright)
    have hflip : oneBitOffspring choice.parent choice.flip_index =
        oneBitOffspring (canonicalLOTZ n k) choice.flip_index := by
      rw [← hkparent]
    exact (hstep _ hflip).trans (hreject _ hdom)
  by_cases hfirstZero : choice.flip_index.val = k
  · have hklt : k < n := by
      have hi := choice.flip_index.isLt
      omega
    have hindex : choice.flip_index = (⟨k, hklt⟩ : Fin n) := by
      apply Fin.ext
      exact hfirstZero
    have hflip : oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n (k + 1) := by
      rw [← hkparent, hindex]
      exact canonicalLOTZ_flip_upper n k hklt
    by_cases hin : k < hi
    · left
      exact (hstep _ hflip).trans (hduplicate (k + 1) ⟨by omega, by omega⟩)
    · have hkedge : k = hi := by omega
      have hflipEdge : oneBitOffspring choice.parent choice.flip_index =
          canonicalLOTZ n (hi + 1) := by
        simpa only [hkedge] using hflip
      right
      right
      refine ⟨by omega, ?_⟩
      calc
        semoStep lotz (canonicalLOTZInterval n lo hi) choice =
            semoSelect lotz (canonicalLOTZInterval n lo hi)
              (canonicalLOTZ n (hi + 1)) := hstep _ hflipEdge
        _ = insert (canonicalLOTZ n (hi + 1))
            (canonicalLOTZInterval n lo hi) :=
          canonicalLOTZ_fresh_select_eq_insert
            (canonicalLOTZInterval n lo hi) (hi + 1) (by omega)
            (canonicalLOTZInterval_family n lo hi hhi)
            (canonicalLOTZInterval_upper_fresh n lo hi (by omega))
        _ = canonicalLOTZInterval n lo (hi + 1) :=
          canonicalLOTZInterval_upper_insert_eq n lo hi hlo
  · have hlastOne : choice.flip_index.val + 1 = k := by omega
    have hkprev : k - 1 < n := by omega
    have hindex : choice.flip_index = (⟨k - 1, hkprev⟩ : Fin n) := by
      apply Fin.ext
      change choice.flip_index.val = k - 1
      omega
    have hforward :
        oneBitOffspring (canonicalLOTZ n (k - 1)) choice.flip_index =
          canonicalLOTZ n k := by
      rw [hindex]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
        (canonicalLOTZ_flip_upper n (k - 1) hkprev)
    have hflipCanonical :
        oneBitOffspring (canonicalLOTZ n k) choice.flip_index =
          canonicalLOTZ n (k - 1) := by
      exact ((lotzCanonical_proposal_parent_iff n k
        (canonicalLOTZ n (k - 1)) choice.flip_index).mp hforward).symm
    have hflip : oneBitOffspring choice.parent choice.flip_index =
        canonicalLOTZ n (k - 1) := by
      rw [← hkparent]
      exact hflipCanonical
    by_cases hin : lo < k
    · left
      exact (hstep _ hflip).trans (hduplicate (k - 1) ⟨by omega, by omega⟩)
    · have hkedge : k = lo := by omega
      have hflipEdge : oneBitOffspring choice.parent choice.flip_index =
          canonicalLOTZ n (lo - 1) := by
        simpa only [hkedge] using hflip
      right
      left
      refine ⟨by omega, ?_⟩
      calc
        semoStep lotz (canonicalLOTZInterval n lo hi) choice =
            semoSelect lotz (canonicalLOTZInterval n lo hi)
              (canonicalLOTZ n (lo - 1)) := hstep _ hflipEdge
        _ = insert (canonicalLOTZ n (lo - 1))
            (canonicalLOTZInterval n lo hi) :=
          canonicalLOTZ_fresh_select_eq_insert
            (canonicalLOTZInterval n lo hi) (lo - 1) (by omega)
            (canonicalLOTZInterval_family n lo hi hhi)
            (canonicalLOTZInterval_lower_fresh n lo hi (by omega) hhi)
        _ = canonicalLOTZInterval n (lo - 1) hi :=
          canonicalLOTZInterval_lower_insert_eq n lo hi (by omega) hlo

end ECRuntimeMOCO
