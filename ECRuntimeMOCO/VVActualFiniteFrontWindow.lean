import ECRuntimeMOCO.VVActualKernelPowerWindow
import ECRuntimeMOCO.VVUniformFrontWindowProbability

/-!
# M1-B3c: common finite-front access on the original VV observation process

Pass A: each Pareto outcome is a positive-reference singleton for the
finite irreducible original kernel.  Verified all-time marginal equality
and the kernel-power identity remove the conditional path-marginal
hypothesis in the earlier uniform-front theorem.  The original (dependent)
Ionescu--Tulcea path law, not an iid proxy, supplies the events.  A common
window length and strictly positive probability apply simultaneously to
all starts and all front members. This closes a necessary unconditional
piece of the block-contraction critical path; conditional restart and
permanent archive retention remain separate obligations.

Pass B: reuse `finiteIrreducibleKernel_uniform_front_window` and the
repaired `vvActual_coordinate_event_eq_kernelPow`.  HPC-unverified.
-/

open MeasureTheory ProbabilityTheory
namespace ECRuntimeMOCO

/-- A common window and strictly positive numerical visit lower bound for
EVERY finite-front element and initial state under the actual VV path law. -/
theorem vvActual_irreducible_uniform_front_window
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (reference : Measure State) (front : Finset State)
    (hmeas : ∀ v ∈ front, MeasurableSet ({v} : Set State))
    (hpositive : ∀ v ∈ front, 0 < reference ({v} : Set State))
    [Kernel.IsIrreducible reference (ECRuntime.transitionKernel P hP)] :
    ∃ N : Nat, ∃ delta : ENNReal, 0 < delta ∧
      ∀ (start v : State), v ∈ front →
        delta ≤ vvFiniteObservationPathLaw P hP start
          (VisitsWithin (fun path : Nat → State => fun k => path k)
            ({v} : Set State) N) := by
  apply finiteIrreducibleKernel_uniform_front_window
    (ECRuntime.transitionKernel P hP) reference front hmeas hpositive
    (fun start => vvFiniteObservationPathLaw P hP start)
    (fun path k => path k)
  intro start t v hv
  simpa only [Set.mem_singleton_iff] using
    (vvActual_coordinate_event_eq_kernelPow
      P hP start t ({v} : Set State) (hmeas v hv))

end ECRuntimeMOCO
