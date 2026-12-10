import ECRuntimeMOCO.LOTZCanonicalReverseObjectiveGeometry

namespace ECRuntimeMOCOTest
example {n k : Nat} (hk : k ≤ n) (i : Fin n) (hi : i.val < k) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring
      (ECRuntimeMOCO.canonicalLOTZ n k) i)).1 = i.val :=
  ECRuntimeMOCO.lotzCanonical_reverse_left_leading hk i hi
example {n k : Nat} (hk : k ≤ n) (i : Fin n) (hi : i.val + 1 < k) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring
      (ECRuntimeMOCO.canonicalLOTZ n k) i)).2 = n - k :=
  ECRuntimeMOCO.lotzCanonical_reverse_left_interior_trailing hk i hi
example {n k : Nat} (hk : k ≤ n) (i : Fin n) (hi : k ≤ i.val) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring
      (ECRuntimeMOCO.canonicalLOTZ n k) i)).2 = i.rev.val :=
  ECRuntimeMOCO.lotzCanonical_reverse_right_trailing hk i hi
example {n k : Nat} (hk : k ≤ n) (i : Fin n) (hi : k < i.val) :
    (ECRuntimeMOCO.lotz (ECRuntimeMOCO.oneBitOffspring
      (ECRuntimeMOCO.canonicalLOTZ n k) i)).1 = k :=
  ECRuntimeMOCO.lotzCanonical_reverse_right_interior_leading hk i hi
end ECRuntimeMOCOTest
