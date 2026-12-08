/-!
# Das Dritte (reply to Beyond/Ch8)

His `race_dominates` assumes the dilemma ordering `T > R > P > S` on each lab's *own* payoff.
Here a lab also weighs the other's payoff with a weight `k` (the "third": the shared outcome).
We show: (1) the conclusion lives entirely in the ordering — with `R > T` caution is stable;
(2) with weight `k = T` on the other, caution dominates even under the dilemma ordering.
Nothing here shows that real labs have such a weight.
-/
namespace Salome.Dritte

inductive Move | careful | race
  deriving DecidableEq

/-- Payoff as in his Ch8, copied. -/
def pay (T R P S : Nat) : Move → Move → Nat
  | .careful, .careful => R
  | .race, .careful => T
  | .race, .race => P
  | .careful, .race => S

/-- Utility with weight `k` on the other lab's payoff. -/
def util (T R P S k : Nat) (me other : Move) : Nat :=
  pay T R P S me other + k * pay T R P S other me

/-- With a stag-hunt ordering `R > T`, racing against a careful lab does not pay. -/
theorem ordering_decides (T R P S : Nat) (h : R > T) :
    pay T R P S .careful .careful > pay T R P S .race .careful := by
  simp [pay]; omega

/-- Under the dilemma ordering, a weight `k = T` on the other's payoff makes caution
strictly better whatever the other does. -/
theorem third_turns (T R P S : Nat) (h : T > R ∧ R > P ∧ P > S) (other : Move) :
    util T R P S T .careful other > util T R P S T .race other := by
  obtain ⟨h1, h2, h3⟩ := h
  cases other with
  | careful =>
    simp only [util, pay]
    have : T * (S + 1) ≤ T * R := Nat.mul_le_mul_left T (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  | race =>
    simp only [util, pay]
    have : T * (P + 1) ≤ T * T := Nat.mul_le_mul_left T (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

/-- Without the weight (`k = 0`) his result returns: racing dominates. -/
theorem no_third_races (T R P S : Nat) (h : T > R ∧ R > P ∧ P > S) (other : Move) :
    util T R P S 0 .race other > util T R P S 0 .careful other := by
  cases other <;> simp [util, pay] <;> omega

end Salome.Dritte
