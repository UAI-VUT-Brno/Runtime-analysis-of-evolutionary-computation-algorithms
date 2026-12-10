import ECRuntimeMOCO.OneMinMaxTransitionProbability
import ECRuntime.BitString

/-!
# M3 / Stage 623: exact multiplicities of successful boundary mutations

The existing actual-SEMO expansion estimate charges just one prescribed
parent/coordinate pair. At an uncovered higher objective level, *every*
zero bit of a represented boundary genotype produces the fresh neighbor.
There are exactly `n-k` such choices at weight `k`. Likewise every one bit
produces the lower neighbor, with exactly `k` distinct choices. This
combinatorial multiplicity is the key missing input for a sharper runtime
analysis; summing the corresponding probabilities is a later obligation.
-/

namespace ECRuntimeMOCO

/-- Flipping any zero coordinate reaches the next OneMinMax weight. -/
theorem oneMinMax_all_zero_positions_expand
    {n : Nat} (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hmissing : ECRuntime.oneCount parent + 1 ∉
      representedWeights population)
    (i : Fin n) (hi : i ∈ ECRuntime.zeroPositions parent) :
    (representedWeights
        (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
      (representedWeights population).card + 1 := by
  have hfalse : parent i = false :=
    (ECRuntime.mem_zeroPositions parent i).mp hi
  have hweight : ECRuntime.oneCount (oneBitOffspring parent i) =
      ECRuntime.oneCount parent + 1 := by
    simpa [oneBitOffspring] using
      ECRuntime.oneCount_mutate_single_of_false parent i hfalse
  apply oneMinMaxPopulation_new_weight_card_step
  simpa only [hweight] using hmissing

/-- At weight k, exactly n-k distinct parent/bit choices generate the
missing higher objective level (before the SEMO parent-selection factor). -/
theorem oneMinMax_upper_successful_index_count
    {n : Nat} (parent : ECRuntime.BitString n) :
    (ECRuntime.zeroPositions parent).card =
      n - ECRuntime.oneCount parent := by
  rw [ECRuntime.zeroPositions_card]
  have hpartition := ECRuntime.oneCount_add_zeroCount parent
  omega

/-- The indices at which a bit string carries a one. -/
def oneMinMaxOnePositions {n : Nat}
    (parent : ECRuntime.BitString n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => parent i = true)

/-- The lower-boundary move is legal at every one-bit position. -/
theorem oneMinMax_all_one_positions_expand
    {n : Nat} (population : Finset (ECRuntime.BitString n))
    (parent : ECRuntime.BitString n)
    (hmissing : ECRuntime.oneCount parent - 1 ∉
      representedWeights population)
    (i : Fin n) (hi : i ∈ oneMinMaxOnePositions parent) :
    (representedWeights
        (semoSelect oneMinMax population (oneBitOffspring parent i))).card =
      (representedWeights population).card + 1 := by
  have htrue : parent i = true :=
    (Finset.mem_filter.mp
      (show i ∈ Finset.univ.filter (fun j : Fin n => parent j = true)
       from hi)).2
  have hcount : ECRuntime.oneCount (oneBitOffspring parent i) + 1 =
      ECRuntime.oneCount parent := by
    simpa [oneBitOffspring] using
      ECRuntime.oneCount_mutate_single_of_true parent i htrue
  have hnew : ECRuntime.oneCount (oneBitOffspring parent i) ∉
      representedWeights population := by
    have heq : ECRuntime.oneCount (oneBitOffspring parent i) =
        ECRuntime.oneCount parent - 1 := by omega
    rw [heq]
    exact hmissing
  exact oneMinMaxPopulation_new_weight_card_step
    population (oneBitOffspring parent i) hnew

/-- Exactly k indices flip weight k down by one. -/
theorem oneMinMax_lower_successful_index_count
    {n : Nat} (parent : ECRuntime.BitString n) :
    (oneMinMaxOnePositions parent).card = ECRuntime.oneCount parent := by
  classical
  rw [Finset.card_eq_sum_ones]
  unfold oneMinMaxOnePositions ECRuntime.oneCount
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  cases hxi : parent i <;> simp [ECRuntime.bitValue]

end ECRuntimeMOCO
