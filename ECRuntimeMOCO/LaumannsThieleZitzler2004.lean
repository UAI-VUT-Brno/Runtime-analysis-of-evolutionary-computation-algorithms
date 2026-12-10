import ECRuntimeMOCO.ParetoArchive
import ECRuntime.LeadingOnes

/-!
# M2: Laumanns, Thiele and Zitzler (2004) - SEMO / LOTZ

The paper maximizes LeadingOnes and TrailingZeros on binary search points.
We reuse the existing LeadingOnes definition, and obtain TrailingZeros by
reversing and complementing the bit string. The finite-population stochastic
kernel and the O(n^2) / Theta(n^3) theorems are not yet approved as Lean statements.
-/

namespace ECRuntimeMOCO

/-- Reverse the bit string and complement all coordinates. -/
def reversedComplement {n : Nat} (x : ECRuntime.BitString n) :
    ECRuntime.BitString n :=
  fun i => !(x i.rev)

/-- Number of trailing zeros, computed by reusing LeadingOnes. -/
def trailingZeros {n : Nat} (x : ECRuntime.BitString n) : Nat :=
  ECRuntime.leadingOnes (reversedComplement x)

/-- Biobjective LeadingOnes-TrailingZeros fitness. -/
def lotz {n : Nat} (x : ECRuntime.BitString n) : Nat × Nat :=
  (ECRuntime.leadingOnes x, trailingZeros x)

/-- The archive of objective vectors reachable from a population. -/
noncomputable def lotzImage {n : Nat}
    (population : Finset (ECRuntime.BitString n)) : Finset (Nat × Nat) :=
  populationImage lotz population

/-- A complete LOTZ Pareto front has all vectors (k,n-k), 0 <= k <= n. -/
def lotzFullFront {n : Nat} (archive : Finset (Nat × Nat)) : Prop :=
  forall k : Nat, k <= n -> (k, n-k) ∈ archive

/-- Deterministic objective-archive update for a given SEMO parent and flip. -/
noncomputable def lotzStep {n : Nat} (archive : Finset (Nat × Nat))
    (parent : ECRuntime.BitString n) (index : Fin n) : Finset (Nat × Nat) :=
  updateArchive archive (lotz (oneBitOffspring parent index))

/-- Deterministic lotz SEMO population step with a legal parent and flip. -/
noncomputable def lotzPopulationStep {n : Nat}
    (population : Finset (ECRuntime.BitString n))
    (choice : SEMOChoice population) : Finset (ECRuntime.BitString n) :=
  semoStep lotz population choice

end ECRuntimeMOCO
