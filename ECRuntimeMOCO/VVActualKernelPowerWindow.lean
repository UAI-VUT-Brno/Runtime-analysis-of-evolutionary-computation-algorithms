import ECRuntimeMOCO.VVActualAllTimeMarginal
import ECRuntimeMOCO.VVActualIrreducibleWindowHit
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# M1-B3: irreducible window hitting on the original observation path

Mathematical pass: kernel composition is measure bind, and Mathlib's
Chapman--Kolmogorov `Kernel.pow_add` identifies a t-fold kernel with t
successive applications of this bind. Combining this identity with the
Proof 97 certified all-time marginal of the genuine Ionescu--Tulcea
observation trajectory discharges the *previously assumed* powered-kernel
marginal hypothesis of `vvFiniteObservationPathLaw_irreducible_window_hit_pos`.
No independently restarted blocks or aperiodicity are assumed. Uniform
conditional restart and permanent archive recovery are separate obligations.

Lean pass: `Kernel.pow_add`, `Kernel.comp_apply`, `Measure.dirac_bind`,
`Measure.map_apply`, and the audited original actual marginal theorem.
-/

open MeasureTheory ProbabilityTheory

namespace ECRuntimeMOCO

/-- Chapman--Kolmogorov in the exact measure-bind recursion used by the VV
trajectory theorem. This is true for the original kernel, not a proxy. -/
theorem vvKernelPower_eq_iteratedBind
    {State : Type*} [MeasurableSpace State]
    (κ : Kernel State State) (start : State) (t : Nat) :
    (κ ^ t) start =
      ((fun μ : Measure State => μ.bind κ)^[t]) (Measure.dirac start) := by
  induction t with
  | zero =>
      -- The monoid unit on endokernels is the Dirac identity kernel.
      -- Keep this conversion explicit: `simp only` will not reduce `1`.
      change (Kernel.id start) = Measure.dirac start
      exact Kernel.id_apply start
  | succ t ih =>
      have hpow : κ ^ (t + 1) = κ.comp (κ ^ t) := by
        calc
          κ ^ (t + 1) = κ ^ (1 + t) := by congr 1; omega
          _ = κ.comp (κ ^ t) := by
            simpa only [pow_one] using (Kernel.pow_add κ 1 t)
      calc
        (κ ^ (t + 1)) start = (κ.comp (κ ^ t)) start := by rw [hpow]
        _ = ((κ ^ t) start).bind κ := Kernel.comp_apply κ (κ ^ t) start
        _ = ((fun μ : Measure State => μ.bind κ)^[t + 1])
              (Measure.dirac start) := by
                rw [ih]
                simp only [Function.iterate_succ_apply']

/-- Unconditional identity for every target event on the *actual* finite
VV observation trajectory. No kernel-power marginal assumption remains. -/
theorem vvActual_coordinate_event_eq_kernelPow
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P) (start : State) (t : Nat)
    (target : Set State) (htarget : MeasurableSet target) :
    vvFiniteObservationPathLaw P hP start
      {path : Nat → State | path t ∈ target} =
    ((ECRuntime.transitionKernel P hP) ^ t) start target := by
  calc
    vvFiniteObservationPathLaw P hP start
        {path : Nat → State | path t ∈ target} =
      (Measure.map (fun path : Nat → State => path t)
        (vvFiniteObservationPathLaw P hP start)) target := by
          rw [Measure.map_apply (measurable_pi_apply t) htarget]
          rfl
    _ = ((fun μ : Measure State =>
          μ.bind (ECRuntime.transitionKernel P hP))^[t])
          (Measure.dirac start) target := by
            rw [vvActual_coordinateMarginal_eq_kernelIterate P hP start t]
    _ = ((ECRuntime.transitionKernel P hP) ^ t) start target := by
          rw [vvKernelPower_eq_iteratedBind]

/-- Irreducibility supplies a positive common finite observation window
on the genuine (non-independent) VV Markov path, without the conditional
kernel-power marginal assumption in the earlier interface theorem. -/
theorem vvActual_irreducible_window_hit_pos
    {State : Type*} [Fintype State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (P : ECRuntime.TransitionMatrix State)
    (hP : ECRuntime.IsStochastic P)
    (reference : Measure State) (target : Set State)
    (htarget : MeasurableSet target) (hpositive : 0 < reference target)
    [Kernel.IsIrreducible reference (ECRuntime.transitionKernel P hP)] :
    ∃ N : Nat, ∀ start : State,
      0 < vvFiniteObservationPathLaw P hP start
        (VisitsWithin (fun path : Nat → State => fun k => path k) target N) := by
  apply vvFiniteObservationPathLaw_irreducible_window_hit_pos
    P hP reference target htarget hpositive
  intro start k
  exact vvActual_coordinate_event_eq_kernelPow P hP start k target htarget

end ECRuntimeMOCO
