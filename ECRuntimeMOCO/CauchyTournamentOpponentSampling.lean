import ECRuntimeMOCO.CauchyTournamentStrictOrdering
import Mathlib.Data.Finset.Powerset

/-!
C2 B3 mathematical pass: the source's each-competitor q DISTINCT opponents
are sampled from the other 2k-1 contestants, not from the competitor's own
index or from repetitions. Legitimate draws are exactly the q-cardinality
subsets of the self-excluding index set. This is the necessary support of
the future uniform sampling kernel and does not assume elitist selection.

Lean pass: use Mathlib `Finset.powersetCard`/`mem_powersetCard` and
`Finset.mem_erase`. Remaining: normalize the uniform law on this support,
independently sample opponents for each contestant, specify all-equal ties,
then map scores to the top-k survivor kernel.
-/
namespace ECRuntimeMOCO

/-- All legal distinct-opponent draws for one competitor among 2k. -/
def epTournamentLegalOpponentSets (k q : Nat) (a : Fin (2 * k)) :
    Finset (Finset (Fin (2 * k))) :=
  (Finset.univ.erase a).powersetCard q

/-- Legal draws have exactly q opponents and never sample oneself. -/
theorem epTournamentLegalOpponentSets_card_and_no_self
    (k q : Nat) (a : Fin (2 * k)) (s : Finset (Fin (2 * k)))
    (hs : s ∈ epTournamentLegalOpponentSets k q a) :
    s.card = q ∧ a ∉ s := by
  have h := Finset.mem_powersetCard.mp hs
  constructor
  · exact h.2
  · intro ha
    exact (Finset.mem_erase.mp (h.1 ha)).1 rfl

end ECRuntimeMOCO
