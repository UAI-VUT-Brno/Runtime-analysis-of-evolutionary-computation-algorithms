import ECRuntimeMOCO.LOTZSourcePotentialBoundary
namespace ECRuntimeMOCOTest
open ECRuntimeMOCO
#check @lotzSourceLowerPotential_nonneg
#check @lotzSourceLowerPotential_full
#check @lotzSourceLowerPotential_singleton
example (n m : Nat) (hm : m ≤ n + 1) :
    0 ≤ lotzSourceLowerPotential n m :=
  lotzSourceLowerPotential_nonneg n m hm
example (n : Nat) : lotzSourceLowerPotential n (n + 1) = 0 :=
  lotzSourceLowerPotential_full n
example (n : Nat) :
    lotzSourceLowerPotential n 1 =
      (n : Real) ^ 2 * ((n : Real) + 1) / 8 :=
  lotzSourceLowerPotential_singleton n
end ECRuntimeMOCOTest
