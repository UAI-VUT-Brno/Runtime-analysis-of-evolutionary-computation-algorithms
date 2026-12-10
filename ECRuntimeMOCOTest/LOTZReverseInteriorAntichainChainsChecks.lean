import ECRuntimeMOCO.LOTZReverseInteriorAntichainChains

namespace ECRuntimeMOCOTest
open ECRuntimeMOCO

example {n k : Nat} (hk : k ≤ n) (i j : Fin n)
    (hi : i.val + 1 < k) (hj : j.val + 1 < k)
    (hij : i.val < j.val) :
    strictDominates (lotz (oneBitOffspring (canonicalLOTZ n k) j))
      (lotz (oneBitOffspring (canonicalLOTZ n k) i)) :=
  lotzCanonical_leftInterior_reverse_strictDominates hk i j hi hj hij

example {n k : Nat} (hk : k ≤ n) (i j : Fin n)
    (hi : k < i.val) (hj : k < j.val) (hij : i.val < j.val) :
    strictDominates (lotz (oneBitOffspring (canonicalLOTZ n k) i))
      (lotz (oneBitOffspring (canonicalLOTZ n k) j)) :=
  lotzCanonical_rightInterior_reverse_strictDominates hk i j hi hj hij

example {n k : Nat} (hk : k ≤ n)
    (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population))
    (i j : Fin n) (hi : i.val + 1 < k) (hj : j.val + 1 < k)
    (hij : i.val < j.val)
    (hmemI : oneBitOffspring (canonicalLOTZ n k) i ∈ population)
    (hmemJ : oneBitOffspring (canonicalLOTZ n k) j ∈ population) : False :=
  lotzCanonical_leftInterior_not_both_mem hk population hanti i j hi hj hij hmemI hmemJ

example {n k : Nat} (hk : k ≤ n)
    (population : Finset (ECRuntime.BitString n))
    (hanti : IsArchiveAntichain (populationImage lotz population))
    (i j : Fin n) (hi : k < i.val) (hj : k < j.val)
    (hij : i.val < j.val)
    (hmemI : oneBitOffspring (canonicalLOTZ n k) i ∈ population)
    (hmemJ : oneBitOffspring (canonicalLOTZ n k) j ∈ population) : False :=
  lotzCanonical_rightInterior_not_both_mem hk population hanti i j hi hj hij hmemI hmemJ

end ECRuntimeMOCOTest
