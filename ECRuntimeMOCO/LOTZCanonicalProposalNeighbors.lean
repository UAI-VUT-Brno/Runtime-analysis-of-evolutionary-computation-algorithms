import ECRuntimeMOCO.LOTZCanonicalMutationAccess

/-!
# M2-B5a — exact potential parent set for a missing canonical LOTZ point

Mathematical pass. A reverse one-bit mutation is the same coordinate flip.
For any missing canonical genotype `canonicalLOTZ n k`, an arbitrary
resident (possibly NONcanonical) can propose that target at coordinate i
if and only if it is the precisely specified reverse-flipped neighbor at
i. This is a precise necessary input for counting **all** actual viable
SEMO parent/bit choices when proving the source's full-front cubic lower
bound. Counting only the two canonical neighbors is not justified for
arbitrary reachable genotype archives; this theorem explicitly retains
all possible noncanonical parents and does not assert that they are absent.

Lean pass. Reuse the previously certified `ECRuntime.mutateWithMask_involutive`.
No surrogate archive dynamics and no extra axiom. The later critical proof
must bound the occupancy of these reverse neighbors *conditional on the
reachable archive*, then upper-bound the transition mass of filling a
missing objective value. This does not by itself prove any runtime bound.
-/

namespace ECRuntimeMOCO

private theorem oneBitOffspring_involutive {n : Nat}
    (x : ECRuntime.BitString n) (i : Fin n) :
    oneBitOffspring (oneBitOffspring x i) i = x := by
  exact ECRuntime.mutateWithMask_involutive x {i}

/-- Exact characterization of every possible parent of a specified
canonical LOTZ point, for the original genotype-level one-bit variation.
In particular, noncanonical predecessors must not be silently discarded. -/
theorem lotzCanonical_proposal_parent_iff (n k : Nat)
    (x : ECRuntime.BitString n) (i : Fin n) :
    oneBitOffspring x i = canonicalLOTZ n k ↔
      x = oneBitOffspring (canonicalLOTZ n k) i := by
  constructor
  · intro h
    calc
      x = oneBitOffspring (oneBitOffspring x i) i :=
        (oneBitOffspring_involutive x i).symm
      _ = oneBitOffspring (canonicalLOTZ n k) i := by rw [h]
  · intro h
    rw [h, oneBitOffspring_involutive]

end ECRuntimeMOCO
