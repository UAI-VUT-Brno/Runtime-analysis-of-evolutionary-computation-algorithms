import ECRuntimeMOCO.LOTZPrefixSuffixDisjoint
namespace ECRuntimeMOCOTest
example {n : Nat} (x : ECRuntime.BitString n) (i : Fin n) :
    ¬ (i.val < ECRuntime.leadingOnes x ∧
        i.rev.val < ECRuntimeMOCO.trailingZeros x) :=
  ECRuntimeMOCO.lotz_prefix_suffix_not_both_strict x i
end ECRuntimeMOCOTest
