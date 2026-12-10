import ECRuntimeMOCO.LOTZIntervalCardinality
import ECRuntimeMOCO.LOTZCanonicalInsertion

/-!
# M2 / Laumanns--Thiele--Zitzler (2004), Stage 542: exact LOTZ interval edges

The earlier stage certified acceptance and cardinality progress from a
contiguous canonical population. We now identify the *entire* next archive:
it is exactly the longer canonical interval, not an abstract insertion.
These are the deterministic state transitions needed by the cubic-runtime
birth-process comparison; proving that all other one-bit offspring are
rejected or preserve interval structure is a separate obligation.
-/

namespace ECRuntimeMOCO

/-- Inserting the next right-hand canonical solution extends the index
interval by exactly one point, including the genotype-level archive. -/
theorem canonicalLOTZInterval_upper_insert_eq (n lo hi : Nat)
    (hlo : lo ≤ hi) :
    insert (canonicalLOTZ n (hi + 1)) (canonicalLOTZInterval n lo hi) =
      canonicalLOTZInterval n lo (hi + 1) := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with hfirst | hrest
    · subst x
      apply Finset.mem_image.mpr
      exact ⟨hi + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hrest
      have hjhi : j ≤ hi := (Finset.mem_Icc.mp hj).2
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, le_trans hjhi (Nat.le_succ hi)⟩, rfl⟩
  · intro hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    by_cases hle : j ≤ hi
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, hle⟩, rfl⟩
    · have hj : j = hi + 1 := by
        have := (Finset.mem_Icc.mp hj).2
        omega
      subst j
      exact Finset.mem_insert_self _ _

/-- Symmetric interval identity when the missing left neighbor is added. -/
theorem canonicalLOTZInterval_lower_insert_eq (n lo hi : Nat)
    (hlo : 0 < lo) (hbound : lo ≤ hi) :
    insert (canonicalLOTZ n (lo - 1)) (canonicalLOTZInterval n lo hi) =
      canonicalLOTZInterval n (lo - 1) hi := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with hfirst | hrest
    · subst x
      apply Finset.mem_image.mpr
      exact ⟨lo - 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hrest
      have hjlo : lo ≤ j := (Finset.mem_Icc.mp hj).1
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_Icc.mpr
        ⟨le_trans (Nat.sub_le lo 1) hjlo, (Finset.mem_Icc.mp hj).2⟩, rfl⟩
  · intro hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    by_cases hle : lo ≤ j
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨j, Finset.mem_Icc.mpr
        ⟨hle, (Finset.mem_Icc.mp hj).2⟩, rfl⟩
    · have hj : j = lo - 1 := by
        have := (Finset.mem_Icc.mp hj).1
        omega
      subst j
      exact Finset.mem_insert_self _ _

/-- The legal upper-front SEMO step has a concrete interval-valued result. -/
theorem canonicalLOTZInterval_upper_legal_transition (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi < n) :
    ∃ choice : SEMOChoice (canonicalLOTZInterval n lo hi),
      semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n lo (hi + 1) := by
  obtain ⟨choice, hchoice⟩ := canonicalLOTZ_upper_legal_insert
    (canonicalLOTZInterval n lo hi) hi hhi
    (canonicalLOTZInterval_upper_mem n lo hi hlo)
    (canonicalLOTZInterval_family n lo hi (by omega))
    (canonicalLOTZInterval_upper_fresh n lo hi hhi)
  exact ⟨choice, hchoice.trans (canonicalLOTZInterval_upper_insert_eq n lo hi hlo)⟩

/-- The legal lower-front SEMO step has a concrete interval-valued result. -/
theorem canonicalLOTZInterval_lower_legal_transition (n lo hi : Nat)
    (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi ≤ n) :
    ∃ choice : SEMOChoice (canonicalLOTZInterval n lo hi),
      semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        canonicalLOTZInterval n (lo - 1) hi := by
  have hk : lo - 1 < n := by omega
  have heq : lo - 1 + 1 = lo := by omega
  obtain ⟨choice, hchoice⟩ := canonicalLOTZ_lower_legal_insert
    (canonicalLOTZInterval n lo hi) (lo - 1) hk
    (by simpa only [heq] using canonicalLOTZInterval_lower_mem n lo hi hbound)
    (canonicalLOTZInterval_family n lo hi hhi)
    (canonicalLOTZInterval_lower_fresh n lo hi hlo hhi)
  refine ⟨choice, ?_⟩
  calc
    semoStep lotz (canonicalLOTZInterval n lo hi) choice =
        insert (canonicalLOTZ n (lo - 1))
          (canonicalLOTZInterval n lo hi) := hchoice
    _ = canonicalLOTZInterval n (lo - 1) hi :=
      canonicalLOTZInterval_lower_insert_eq n lo hi hlo hbound

end ECRuntimeMOCO
