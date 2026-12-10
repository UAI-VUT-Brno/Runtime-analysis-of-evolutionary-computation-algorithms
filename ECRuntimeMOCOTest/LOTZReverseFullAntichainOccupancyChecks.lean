import ECRuntimeMOCO.LOTZReverseFullAntichainOccupancy

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

example {n k : Nat} (hk : k ≤ n) (i j : Fin n)
    (hi : i.val < k) (hj : j.val < k) (hij : i.val < j.val) :
    strictDominates (lotz (oneBitOffspring (canonicalLOTZ n k) j))
      (lotz (oneBitOffspring (canonicalLOTZ n k) i)) :=
  lotzCanonical_left_reverse_strictDominates hk i j hi hj hij

example {n k : Nat} (hk : k ≤ n) (i j : Fin n)
    (hi : k ≤ i.val) (hj : k ≤ j.val) (hij : i.val < j.val) :
    strictDominates (lotz (oneBitOffspring (canonicalLOTZ n k) i))
      (lotz (oneBitOffspring (canonicalLOTZ n k) j)) :=
  lotzCanonical_right_reverse_strictDominates hk i j hi hj hij

example {n k : Nat} (hk : k ≤ n)
    (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => i.val < k ∧
        oneBitOffspring (canonicalLOTZ n k) i ∈ population)).card ≤ 1 :=
  lotzCanonical_left_reverse_at_most_one hk population hanti

example {n k : Nat} (hk : k ≤ n)
    (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => k ≤ i.val ∧
        oneBitOffspring (canonicalLOTZ n k) i ∈ population)).card ≤ 1 :=
  lotzCanonical_right_reverse_at_most_one hk population hanti

example {n k : Nat} (hk : k ≤ n)
    (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population)) :
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => oneBitOffspring (canonicalLOTZ n k) i ∈ population)).card ≤ 2 :=
  lotzCanonical_reverse_present_indices_card_le_two hk population hanti
end ECRuntimeMOCOTest
