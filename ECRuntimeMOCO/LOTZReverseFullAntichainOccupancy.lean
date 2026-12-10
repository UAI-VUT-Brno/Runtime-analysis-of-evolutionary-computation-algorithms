import ECRuntimeMOCO.LOTZReverseInteriorAntichainChains
import ECRuntimeMOCO.LOTZCanonicalProposalNeighbors
import ECRuntimeMOCO.LOTZCanonicalMutationAccess

/-!
# M2-B5g — all reverse-neighbor chains, including both canonical boundaries

Pass A. In a Pareto-antichain archive, all parents one flip away from a
missing canonical LOTZ point lie in two dominance chains. The certified
interior-chain theorem leaves one extreme on each side: flipping the last
one (left boundary) or the first zero (right boundary) produces the adjacent
canonical Pareto point. These boundary neighbors strictly dominate every
strict interior reverse neighbor on the same side. Thus at most one member
of each side can reside in a true archive; at most two reverse-neighbor
*indices* are occupied in total. This proof does not discard noncanonical
parents and does not assume the population is a canonical interval.

This establishes the geometric occupancy ingredient; its conversion into a
uniform conditional discovery-hazard bound and an Omega(n^3) stopping-time
bound for the original SEMO process are separate critical obligations.

Pass B. Reuse certified mutation involution, canonical flip identity,
LOTZ objective geometry and the real genotype-level antichain invariant.
-/

namespace ECRuntimeMOCO

private theorem lotzCanonical_reverse_left_boundary {n k : Nat}
    (hk : k ≤ n) (i : Fin n) (hi : i.val + 1 = k) :
    lotz (oneBitOffspring (canonicalLOTZ n k) i) =
      (k - 1, n - (k - 1)) := by
  have hkn : k - 1 < n := by omega
  have hflip : oneBitOffspring (canonicalLOTZ n (k - 1)) i =
      canonicalLOTZ n k := by
    have hidx : i = (⟨k - 1, hkn⟩ : Fin n) := by
      apply Fin.ext
      change i.val = k - 1
      omega
    rw [hidx]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
      canonicalLOTZ_flip_upper n (k - 1) hkn
  have hreverse := (lotzCanonical_proposal_parent_iff n k
    (canonicalLOTZ n (k - 1)) i).mp hflip
  rw [← hreverse]
  exact lotz_canonicalLOTZ n (k - 1) (by omega)

private theorem lotzCanonical_reverse_right_boundary {n k : Nat}
    (_hk : k ≤ n) (i : Fin n) (hi : i.val = k) :
    lotz (oneBitOffspring (canonicalLOTZ n k) i) =
      (k + 1, n - (k + 1)) := by
  have hkn : k < n := by omega
  have hidx : i = (⟨k, hkn⟩ : Fin n) := Fin.ext hi
  rw [hidx, canonicalLOTZ_flip_upper n k hkn]
  exact lotz_canonicalLOTZ n (k + 1) (by omega)

/-- Any earlier left reverse neighbor is strictly dominated by the later
left reverse neighbor, *including* the last-one boundary. -/
theorem lotzCanonical_left_reverse_strictDominates {n k : Nat}
    (hk : k ≤ n) (i j : Fin n)
    (hi : i.val < k) (hj : j.val < k) (hij : i.val < j.val) :
    strictDominates
      (lotz (oneBitOffspring (canonicalLOTZ n k) j))
      (lotz (oneBitOffspring (canonicalLOTZ n k) i)) := by
  by_cases hjboundary : j.val + 1 = k
  · have hiinside : i.val + 1 < k := by omega
    have hi1 := lotzCanonical_reverse_left_leading hk i hi
    have hi2 := lotzCanonical_reverse_left_interior_trailing hk i hiinside
    have hj1 := lotzCanonical_reverse_left_boundary hk j hjboundary
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hj1, hi1]; dsimp; omega
    · rw [hj1, hi2]; dsimp; omega
    · intro heq
      have hf := congrArg Prod.fst heq
      rw [hj1, hi1] at hf
      dsimp at hf
      omega
  · have hiinside : i.val + 1 < k := by omega
    have hjinside : j.val + 1 < k := by omega
    exact lotzCanonical_leftInterior_reverse_strictDominates
      hk i j hiinside hjinside hij

/-- Any earlier right reverse neighbor strictly dominates the later one,
*including* the first-zero boundary. -/
theorem lotzCanonical_right_reverse_strictDominates {n k : Nat}
    (hk : k ≤ n) (i j : Fin n)
    (hi : k ≤ i.val) (hj : k ≤ j.val) (hij : i.val < j.val) :
    strictDominates
      (lotz (oneBitOffspring (canonicalLOTZ n k) i))
      (lotz (oneBitOffspring (canonicalLOTZ n k) j)) := by
  by_cases hiboundary : i.val = k
  · have hjinside : k < j.val := by omega
    have hiobj := lotzCanonical_reverse_right_boundary hk i hiboundary
    have hjfirst := lotzCanonical_reverse_right_interior_leading hk j hjinside
    have hjsecond := lotzCanonical_reverse_right_trailing hk j (by omega)
    have hrev : j.rev.val < n - (k + 1) := by
      have hsum : j.val + j.rev.val + 1 = n := by
        change j.val + (n - (j.val + 1)) + 1 = n
        omega
      omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hiobj, hjfirst]; dsimp; omega
    · rw [hiobj, hjsecond]; dsimp; omega
    · intro heq
      have hf := congrArg Prod.fst heq
      rw [hiobj, hjfirst] at hf
      dsimp at hf
      omega
  · have hiinside : k < i.val := by omega
    have hjinside : k < j.val := by omega
    exact lotzCanonical_rightInterior_reverse_strictDominates
      hk i j hiinside hjinside hij

/-- The complete left chain contains at most one stored parent in any
archive obeying the *genuine* LOTZ objective-antichain invariant. -/
theorem lotzCanonical_left_reverse_at_most_one {n k : Nat}
    (hk : k ≤ n) (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => i.val < k ∧
        oneBitOffspring (canonicalLOTZ n k) i ∈ population)).card ≤ 1 := by
  classical
  let s := (Finset.univ : Finset (Fin n)).filter
    (fun i => i.val < k ∧
      oneBitOffspring (canonicalLOTZ n k) i ∈ population)
  change s.card ≤ 1
  by_cases hzero : s.card = 0
  · omega
  · obtain ⟨i, hi⟩ : s.Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    have hsub : s ⊆ {i} := by
      intro j hj
      have hji := (Finset.mem_filter.mp hj).2
      have hii := (Finset.mem_filter.mp hi).2
      have heq : j = i := by
        by_contra hne
        have hlt : j.val < i.val ∨ i.val < j.val := by
          have hneval : j.val ≠ i.val := fun h => hne (Fin.ext h)
          omega
        rcases hlt with hlt | hlt
        · have ha : lotz (oneBitOffspring (canonicalLOTZ n k) j) ∈
            populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hji.2, rfl⟩
          have hb : lotz (oneBitOffspring (canonicalLOTZ n k) i) ∈
              populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hii.2, rfl⟩
          exact hanti _ ha _ hb
            (lotzCanonical_left_reverse_strictDominates
              hk j i hji.1 hii.1 hlt)
        · have ha : lotz (oneBitOffspring (canonicalLOTZ n k) i) ∈
            populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hii.2, rfl⟩
          have hb : lotz (oneBitOffspring (canonicalLOTZ n k) j) ∈
              populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hji.2, rfl⟩
          exact hanti _ ha _ hb
            (lotzCanonical_left_reverse_strictDominates
              hk i j hii.1 hji.1 hlt)
      exact Finset.mem_singleton.mpr heq
    exact (Finset.card_le_card hsub).trans (by simp)

/-- The complete right chain (including the first-zero boundary) contains
at most one actual stored parent. -/
theorem lotzCanonical_right_reverse_at_most_one {n k : Nat}
    (hk : k ≤ n) (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => k ≤ i.val ∧
        oneBitOffspring (canonicalLOTZ n k) i ∈ population)).card ≤ 1 := by
  classical
  let s := (Finset.univ : Finset (Fin n)).filter
    (fun i => k ≤ i.val ∧
      oneBitOffspring (canonicalLOTZ n k) i ∈ population)
  change s.card ≤ 1
  by_cases hzero : s.card = 0
  · omega
  · obtain ⟨i, hi⟩ : s.Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    have hsub : s ⊆ {i} := by
      intro j hj
      have hji := (Finset.mem_filter.mp hj).2
      have hii := (Finset.mem_filter.mp hi).2
      have heq : j = i := by
        by_contra hne
        have hlt : j.val < i.val ∨ i.val < j.val := by
          have hneval : j.val ≠ i.val := fun h => hne (Fin.ext h)
          omega
        rcases hlt with hlt | hlt
        · have ha : lotz (oneBitOffspring (canonicalLOTZ n k) i) ∈
            populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hii.2, rfl⟩
          have hb : lotz (oneBitOffspring (canonicalLOTZ n k) j) ∈
              populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hji.2, rfl⟩
          exact hanti _ ha _ hb
            (lotzCanonical_right_reverse_strictDominates
              hk j i hji.1 hii.1 hlt)
        · have ha : lotz (oneBitOffspring (canonicalLOTZ n k) i) ∈
            populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hii.2, rfl⟩
          have hb : lotz (oneBitOffspring (canonicalLOTZ n k) j) ∈
              populationImage lotz population := by
            change _ ∈ population.image lotz
            exact Finset.mem_image.mpr ⟨_, hji.2, rfl⟩
          exact hanti _ hb _ ha
            (lotzCanonical_right_reverse_strictDominates
              hk i j hii.1 hji.1 hlt)
      exact Finset.mem_singleton.mpr heq
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Occupancy of ALL one-bit proposers of a canonical LOTZ point, even
with noncanonical genotypes and both boundary neighbors, is at most two. -/
theorem lotzCanonical_reverse_present_indices_card_le_two {n k : Nat}
    (hk : k ≤ n) (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => oneBitOffspring (canonicalLOTZ n k) i ∈ population)).card ≤ 2 := by
  classical
  let s := (Finset.univ : Finset (Fin n)).filter
    (fun i => oneBitOffspring (canonicalLOTZ n k) i ∈ population)
  let left := (Finset.univ : Finset (Fin n)).filter
    (fun i => i.val < k ∧
      oneBitOffspring (canonicalLOTZ n k) i ∈ population)
  let right := (Finset.univ : Finset (Fin n)).filter
    (fun i => k ≤ i.val ∧
      oneBitOffspring (canonicalLOTZ n k) i ∈ population)
  have hs : s ⊆ left ∪ right := by
    intro i hi
    have hmember := (Finset.mem_filter.mp hi).2
    by_cases hk' : i.val < k
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨hk', hmember⟩⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨by omega, hmember⟩⟩))
  have hl : left.card ≤ 1 :=
    lotzCanonical_left_reverse_at_most_one hk population hanti
  have hr : right.card ≤ 1 :=
    lotzCanonical_right_reverse_at_most_one hk population hanti
  calc
    s.card ≤ (left ∪ right).card := Finset.card_le_card hs
    _ ≤ left.card + right.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

end ECRuntimeMOCO
