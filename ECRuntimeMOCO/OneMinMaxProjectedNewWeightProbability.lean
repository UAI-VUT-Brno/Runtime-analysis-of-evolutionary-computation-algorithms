import ECRuntimeMOCO.OneMinMaxProjectedNewWeightChoices
import ECRuntimeMOCO.OneMinMaxPopulationSize

/-!
# M3-B6l — normalized genuine parent/bit event mass

Pass A. For a source-valid nonempty archive and n>0, SEMO samples one
stored genotype and then one coordinate, independently and uniformly.
Every resulting (parent,coordinate) pair has probability
1/(archive.card*n), and the event that selection adds a specified missing
objective weight is the *actual genotype selector's* event. The HPC-
certified M3-B6k theorem identifies the numbers of these successful
choices for archives representing identical weight sets. Certified weight
uniqueness also makes their parent-selection denominators identical.
Consequently these normalized event probabilities are identical. This is
an operator-level probability statement, not only a cardinality statement.

It does NOT yet prove the pushforward of the entire finite transition
matrix, including the no-change outcome; that equality and the source's
objective-tie implementation remain the first critical open obligations.

Pass B. Reuse the certified actual post-selection count M3-B6k and
`oneMinMaxWeightUnique_card_eq`. No proxy transition law or extra axiom.
HPC-unverified.
-/

namespace ECRuntimeMOCO
open scoped BigOperators

/-- Actual uniformly sampled SEMO parent/flip probability of adding the
specified previously missing weight, computed before grouping by next
full genotype population. -/
noncomputable def oneMinMaxNewWeightChoiceProbability {n : Nat}
    (population : Finset (ECRuntime.BitString n)) (target : Nat) : Real :=
  ∑ x ∈ population, ∑ i : Fin n,
    if representedWeights (semoSelect oneMinMax population
          (oneBitOffspring x i)) = insert target (representedWeights population)
    then (1 / ((population.card : Real) * (n : Real))) else 0

/-- Normalized *actual* OneMinMax addition-event masses coincide for
weight-equivalent archives. Unlike mere support transfer, this equality
includes multiplicities and the uniform parent/coordinate denominator. -/
theorem oneMinMax_newWeightChoiceProbability_eq {n : Nat}
    (p q : Finset (ECRuntime.BitString n))
    (hp : oneMinMaxWeightUnique p) (hq : oneMinMaxWeightUnique q)
    (hweights : representedWeights p = representedWeights q)
    (target : Nat) (hmissing : target ∉ representedWeights p) :
    oneMinMaxNewWeightChoiceProbability p target =
      oneMinMaxNewWeightChoiceProbability q target := by
  classical
  have hcard : p.card = q.card := by
    rw [oneMinMaxWeightUnique_card_eq p hp,
      oneMinMaxWeightUnique_card_eq q hq, hweights]
  let c : Real := 1 / ((p.card : Real) * (n : Real))
  have hc : c = 1 / ((q.card : Real) * (n : Real)) := by
    dsimp [c]
    rw [hcard]
  have hmass (pop : Finset (ECRuntime.BitString n)) (c' : Real) :
      (∑ x ∈ pop, ∑ i : Fin n,
        if representedWeights (semoSelect oneMinMax pop
              (oneBitOffspring x i)) = insert target (representedWeights pop)
        then c' else 0) =
      (∑ x ∈ pop, ((Finset.univ.filter (fun i : Fin n =>
        representedWeights (semoSelect oneMinMax pop
              (oneBitOffspring x i)) =
          insert target (representedWeights pop))).card : Real)) * c' := by
    calc
      _ = ∑ x ∈ pop, ((Finset.univ.filter (fun i : Fin n =>
        representedWeights (semoSelect oneMinMax pop
              (oneBitOffspring x i)) =
          insert target (representedWeights pop))).card : Real) * c' := by
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
      _ = _ := by rw [Finset.sum_mul]
  have hcounts := oneMinMax_projectedNewWeightChoiceCount_eq
    p q hp hq hweights target hmissing
  have hcountsReal := congrArg (fun a : Nat => (a : Real)) hcounts
  have hcast :
      (∑ x ∈ p, ((Finset.univ.filter (fun i : Fin n =>
        representedWeights (semoSelect oneMinMax p
              (oneBitOffspring x i)) =
          insert target (representedWeights p))).card : Real)) =
      (∑ y ∈ q, ((Finset.univ.filter (fun j : Fin n =>
        representedWeights (semoSelect oneMinMax q
              (oneBitOffspring y j)) =
          insert target (representedWeights q))).card : Real)) := by
    simpa only [Nat.cast_sum] using hcountsReal
  calc
    oneMinMaxNewWeightChoiceProbability p target =
        (∑ x ∈ p, ((Finset.univ.filter (fun i : Fin n =>
          representedWeights (semoSelect oneMinMax p
                (oneBitOffspring x i)) =
            insert target (representedWeights p))).card : Real)) * c := by
      simpa only [oneMinMaxNewWeightChoiceProbability, c] using hmass p c
    _ = (∑ y ∈ q, ((Finset.univ.filter (fun j : Fin n =>
          representedWeights (semoSelect oneMinMax q
                (oneBitOffspring y j)) =
            insert target (representedWeights q))).card : Real)) * c := by
      rw [hcast]
    _ = oneMinMaxNewWeightChoiceProbability q target := by
      rw [hc]
      exact (hmass q (1 / ((q.card : Real) * (n : Real)))).symm

end ECRuntimeMOCO
