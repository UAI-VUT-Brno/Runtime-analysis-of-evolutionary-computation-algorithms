import ECRuntimeMOCO.VVTimeZeroTrajMeasureBridge
import ECRuntimeMOCO.VVTimeIndexedConditionalKernel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# M1-B4a — genuine conditional distribution of the VV next observation

Pass A. A finite irreducible chain's unconditional window probability
is insufficient for geometric nonvisit contraction. We need to restart
from *the observed past*. Mathlib's `Kernel.condDistrib_trajMeasure`
is the regular-conditional-distribution identity for the Ionescu--Tulcea
path law. The previously certified `vvFiniteObservationPathLaw_eq_trajMeasure`
identifies THAT law with the true VV process; `transitionHistoryKernel`
uses the last observation and the exact original matrix. Thus, for every
time and for almost every observed prefix, the conditional next state
has the genuine transition row. This is the first source-faithful bridge
toward a multi-step conditional restart. The full finite-block joint law,
front-window minorization, and archive retention remain open.

The Standard Borel hypothesis is explicit because regular conditional
probabilities are not automatically available on arbitrary measurable
spaces; a finite discrete source state satisfies it. No independence,
aperiodicity, or replacement process is assumed.

Pass B. Reuse the audited full-path identity and Mathlib's original
`Kernel.condDistrib_trajMeasure`. Candidate: HPC-unverified.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- The actual VV path-law wrapper has the same certified normalization as
its original Ionescu--Tulcea construction. This typeclass instance is needed
while elaborating regular conditional distributions in theorem *statements*;
a `letI` inside a proof is too late for that elaboration. -/
instance instVVActualConditionalProbability {State : Type*}
    [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) :
    IsProbabilityMeasure (vvFiniteObservationPathLaw P hP start) :=
  vvFiniteObservationPathLaw_probability P hP start

set_option maxHeartbeats 800000
/-- Given the genuine VV past up to t, the regular conditional law of the
next observation is exactly the original stochastic-matrix history row,
for almost every observed prefix. -/
theorem vvActual_condDistrib_next_eq_transitionHistory_ae
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State] [StandardBorelSpace State]
    [Nonempty State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat) :
    (fun history =>
      ProbabilityTheory.condDistrib
        (fun path : Nat → State => path (t + 1))
        (Preorder.frestrictLe t)
        (vvFiniteObservationPathLaw P hP start) history) =ᵐ[
          Measure.map (Preorder.frestrictLe t)
            (vvFiniteObservationPathLaw P hP start)]
      (fun history => ECRuntime.transitionHistoryKernel P hP t history) := by
  -- Keep the genuine adapted Markov family explicit. Avoid unfolding the
  -- entire path measure during typeclass search at every conversion.
  letI : ∀ s, IsMarkovKernel (ECRuntime.transitionHistoryKernel P hP s) :=
    fun _ => inferInstance
  -- Establish the statement first for Mathlib's original trajectory.
  -- Transport it across the *certified whole-path measure equality* using
  -- a typeclass-aware simplification, not `rw` on the dependent measure
  -- argument of `condDistrib` (which has an ill-typed rewrite motive).
  have htraj := Kernel.condDistrib_trajMeasure
    (X := fun _ : Nat => State)
    (μ₀ := Measure.dirac start)
    (κ := fun s => ECRuntime.transitionHistoryKernel P hP s)
    (a := t)
  simpa only [vvFiniteObservationPathLaw_eq_trajMeasure] using htraj

end ECRuntimeMOCO
