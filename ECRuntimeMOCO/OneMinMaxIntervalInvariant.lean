import ECRuntimeMOCO.OneMinMaxOneBitNeighbors

/-!
# M3 / Proof 63: source-faithful singleton-start interval invariant

Pass A. The actual OneMinMax SEMO archive represents one weight for each
accepted objective vector. Starting with one parent, represented weights
form a closed integer interval. A genuine one-bit offspring changes the
weight by exactly one, and the certified selector equation adds that weight
without deleting old weights. Hence the weight set stays an interval:
inside weights do nothing, a new weight below extends the lower endpoint
by one, and a new weight above extends the upper endpoint by one.  This
is the first necessary invariant for the *matching lower bound*: on a
contiguous interval the successful parent/bit coordinates are exactly its
outward endpoints. No artificial selection or independent hazard is assumed.

Pass B. Reuse `oneMinMax_step_representedWeights` and
`oneCount_oneBitOffspring_neighbor`. All arithmetic about interval bounds
is Presburger arithmetic and is discharged by `omega`, while Mathlib's
`Finset.mem_Icc` and finite-set extensionality establish set equalities.
The statements are UNVERIFIED until independent HPC checks pass; the
exact expansion probability and expected-time lower bound remain open.
-/

namespace ECRuntimeMOCO

/-- The represented weights form a nonempty closed interval within 0..n. -/
def oneMinMaxIntervalWeights {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Prop :=
  ∃ lo hi : Nat, lo ≤ hi ∧ hi ≤ n ∧
    representedWeights population = Finset.Icc lo hi

/-- The source-valid single-genotype initialization has interval weights. -/
theorem oneMinMaxIntervalWeights_singleton {n : Nat}
    (parent : ECRuntime.BitString n) :
    oneMinMaxIntervalWeights ({parent} : Finset (ECRuntime.BitString n)) := by
  classical
  refine ⟨ECRuntime.oneCount parent, ECRuntime.oneCount parent,
    le_refl _, ECRuntime.oneCount_le parent, ?_⟩
  simp [representedWeights]

/-- One actual uniform-parent/one-bit SEMO choice preserves interval
occupation, even when its offspring's weight was already represented. -/
theorem oneMinMaxIntervalWeights_step {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population)
    (hinterval : oneMinMaxIntervalWeights population) :
    oneMinMaxIntervalWeights (oneMinMaxPopulationStep population choice) := by
  classical
  obtain ⟨lo, hi, hlohi, hhin, hweights⟩ := hinterval
  let w : Nat := ECRuntime.oneCount
    (oneBitOffspring choice.parent choice.flip_index)
  have hwn : w ≤ n := ECRuntime.oneCount_le _
  have hparent : lo ≤ ECRuntime.oneCount choice.parent ∧
      ECRuntime.oneCount choice.parent ≤ hi := by
    have hp : ECRuntime.oneCount choice.parent ∈ representedWeights population :=
      Finset.mem_image.mpr ⟨choice.parent, choice.parent_mem, rfl⟩
    rw [hweights] at hp
    exact Finset.mem_Icc.mp hp
  have hadj := oneCount_oneBitOffspring_neighbor
    choice.parent choice.flip_index
  change ∃ a b : Nat, a ≤ b ∧ b ≤ n ∧
    representedWeights (oneMinMaxPopulationStep population choice) =
      Finset.Icc a b
  rw [oneMinMax_step_representedWeights, hweights]
  change ∃ a b : Nat, a ≤ b ∧ b ≤ n ∧
    insert w (Finset.Icc lo hi) = Finset.Icc a b
  by_cases hbelow : w < lo
  · have hnear : w + 1 = lo := by
      rcases hadj with hplus | hminus <;> omega
    refine ⟨w, hi, by omega, hhin, ?_⟩
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  · by_cases habove : hi < w
    · have hnear : w = hi + 1 := by
        rcases hadj with hplus | hminus <;> omega
      refine ⟨lo, w, by omega, hwn, ?_⟩
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    · have hinside : w ∈ Finset.Icc lo hi :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨lo, hi, hlohi, hhin, ?_⟩
      simp [hinside]

end ECRuntimeMOCO
