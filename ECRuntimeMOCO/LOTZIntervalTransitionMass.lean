import ECRuntimeMOCO.LOTZIntervalTransitions

/-!
# M2 / Laumanns--Thiele--Zitzler (2004), Stage 547: real interval-step mass

The full interval identity, the accepted mutation, and the exact stochastic
SEMO weight are combined. This is a probability statement for a concrete
source and destination *population*, not just the existence of a valid
parent/mutation pair. A true birth-process runtime comparison still requires
closure of the reachable interval class under all one-bit outcomes.
-/

namespace ECRuntimeMOCO

/-- The real SEMO transition weight for extending the canonical right
LOTZ boundary is at least the probability of selecting its endpoint and
the appropriate bit. -/
theorem canonicalLOTZInterval_upper_transition_mass (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi < n) :
    1 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) ≤
      semoTransitionWeight lotz (canonicalLOTZInterval n lo hi)
        (canonicalLOTZInterval n lo (hi + 1)) := by
  obtain ⟨next, heq, _hcard, hprob⟩ :=
    canonicalLOTZInterval_upper_progress n lo hi hlo hhi
  subst next
  simpa only [canonicalLOTZInterval_upper_insert_eq n lo hi hlo] using hprob

/-- The symmetric lower LOTZ endpoint transition has the same quantitative
one-parent/one-bit bound. -/
theorem canonicalLOTZInterval_lower_transition_mass (n lo hi : Nat)
    (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi ≤ n) :
    1 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) ≤
      semoTransitionWeight lotz (canonicalLOTZInterval n lo hi)
        (canonicalLOTZInterval n (lo - 1) hi) := by
  obtain ⟨next, heq, _hcard, hprob⟩ :=
    canonicalLOTZInterval_lower_progress n lo hi hlo hbound hhi
  subst next
  simpa only [canonicalLOTZInterval_lower_insert_eq n lo hi hlo hbound] using hprob

/-- A bounded canonical LOTZ interval has no more than n+1 selectable
parents; therefore the progress bound is dimension-only. -/
theorem canonicalLOTZInterval_choice_floor (n lo hi : Nat)
    (hn : 0 < n) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      1 / (((canonicalLOTZInterval n lo hi).card : Real) * (n : Real)) := by
  have hcard := canonicalLOTZInterval_card_le n lo hi hhi
  have hnonempty : (canonicalLOTZInterval n lo hi).Nonempty :=
    ⟨canonicalLOTZ n hi, canonicalLOTZInterval_upper_mem n lo hi hlo⟩
  have hcpos : (0 : Real) < ((canonicalLOTZInterval n lo hi).card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr hnonempty)
  have hnreal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hmaxpos : (0 : Real) < ((n + 1 : Nat) : Real) := by
    exact_mod_cast Nat.zero_lt_succ n
  have hsmall : 0 < ((canonicalLOTZInterval n lo hi).card : Real) * (n : Real) :=
    mul_pos hcpos hnreal
  have hbig : 0 < ((n + 1 : Nat) : Real) * (n : Real) :=
    mul_pos hmaxpos hnreal
  have hle : ((canonicalLOTZInterval n lo hi).card : Real) * (n : Real) ≤
      ((n + 1 : Nat) : Real) * (n : Real) := by
    apply mul_le_mul_of_nonneg_right _ hnreal.le
    exact_mod_cast hcard
  apply (div_le_div_iff₀ hbig hsmall).2
  simpa only [one_mul] using hle

/-- A dimension-only lower bound for the specific upper interval transition. -/
theorem canonicalLOTZInterval_upper_uniform_mass (n lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi < n) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      semoTransitionWeight lotz (canonicalLOTZInterval n lo hi)
        (canonicalLOTZInterval n lo (hi + 1)) := by
  exact le_trans
    (canonicalLOTZInterval_choice_floor n lo hi (by omega) hlo (by omega))
    (canonicalLOTZInterval_upper_transition_mass n lo hi hlo hhi)

/-- A dimension-only lower bound for the specific lower interval transition. -/
theorem canonicalLOTZInterval_lower_uniform_mass (n lo hi : Nat)
    (hlo : 0 < lo) (hbound : lo ≤ hi) (hhi : hi ≤ n) :
    1 / (((n + 1 : Nat) : Real) * (n : Real)) ≤
      semoTransitionWeight lotz (canonicalLOTZInterval n lo hi)
        (canonicalLOTZInterval n (lo - 1) hi) := by
  have hn : 0 < n := by omega
  exact le_trans
    (canonicalLOTZInterval_choice_floor n lo hi hn hbound hhi)
    (canonicalLOTZInterval_lower_transition_mass n lo hi hlo hbound hhi)

end ECRuntimeMOCO
