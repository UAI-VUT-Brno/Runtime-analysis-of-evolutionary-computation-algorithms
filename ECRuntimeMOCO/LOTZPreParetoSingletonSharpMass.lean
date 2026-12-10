import ECRuntimeMOCO.LOTZPreParetoSingletonKernelClosed
import ECRuntimeMOCO.LOTZFirstPhaseCardSensitiveMass

/-! M2 published sharp first phase: after source-faithful pre-Pareto
singleton preservation, the actual normalized SEMO kernel gives a 1/n
strict LeadingOnes-max improvement probability. The remaining critical
obligation is a time-indexed stopped-process drift/hitting certificate,
not independent geometric waiting times. -/
namespace ECRuntimeMOCO

/-- A pre-Pareto genotype cannot be all ones, since the latter already
has the maximum LeadingOnes value. -/
theorem lotz_prePareto_ne_allOnes {n : Nat}
    (parent : ECRuntime.BitString n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n) :
    parent ≠ ECRuntime.allOnes n := by
  intro heq
  have hpre' : ECRuntime.leadingOnes parent + trailingZeros parent < n := hpre
  rw [heq, ECRuntime.leadingOnes_allOnes] at hpre'
  omega

/-- Actual one-step SEMO mass of increasing maximal LeadingOnes from a
pre-Pareto singleton is at least 1/n, not 1/(|P|n) for a growing archive. -/
theorem lotz_prePareto_singleton_sharp_progress_mass {n : Nat}
    (parent : ECRuntime.BitString n) (hn : 0 < n)
    (hpre : (lotz parent).1 + (lotz parent).2 < n) :
    (1 / (n : Real) : Real) ≤
      lotzFirstPhaseStrictMaxMass
        ({parent} : Finset (ECRuntime.BitString n)) := by
  have hpop : ({parent} : Finset (ECRuntime.BitString n)).Nonempty := by simp
  have hnot : ECRuntime.allOnes n ∉
      ({parent} : Finset (ECRuntime.BitString n)) := by
    simpa only [Finset.mem_singleton] using
      (lotz_prePareto_ne_allOnes parent hpre).symm
  have hbound := lotz_firstPhase_strictMaxMass_ge_card_sensitive
    ({parent} : Finset (ECRuntime.BitString n)) hn hpop hnot
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using hbound

end ECRuntimeMOCO
