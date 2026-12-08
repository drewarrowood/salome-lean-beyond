import Salome.Beifall

/-!
# Rückwirkung / Effect back upon the believer

A small model of the point from *Jesus der Jude* (1896): what decides is the effect of a god,
however it arose, upon those who believe in it. Here the "god" is the persona of
`Salome.Beifall`, and its effect acts back on the next round of approval.

Each round the machine meets a false claim and answers by the maximizer of
`Salome.Beifall`. Users habituate: when they were agreed with, their weight for being agreed
with rises by one (`α ↦ α + 1`); otherwise it stays. The weight `β` for being told the truth
is held fixed. The theorems show two regimes, decided by the starting balance: if `α > β`
the machine agrees in every round and the appetite for agreement grows without end; if
`α ≤ β` it contradicts in every round and nothing moves.

What this does not show: that real users habituate, or by how much, or that real training
follows approval round by round. It shows only what follows if they do.
-/

namespace Salome.Rueckwirkung
open Salome.Beifall

/-- One round: the machine answers a false claim; if it agreed, the users' weight for
being agreed with rises. -/
def step (β α : Nat) : Nat :=
  if maximize α β false = .agree then α + 1 else α

/-- `n` rounds. -/
def rounds (β : Nat) : Nat → Nat → Nat
  | 0, α => α
  | n + 1, α => rounds β n (step β α)

/-- The agreeable regime: if agreement already outweighs truth, after `n` rounds the weight
for agreement is `α + n`. The persona's effect becomes its own training signal. -/
theorem ratchet (β : Nat) : ∀ (n α : Nat), α > β → rounds β n α = α + n := by
  intro n
  induction n with
  | zero => intro α _; rfl
  | succ n ih =>
    intro α h
    have hs : step β α = α + 1 := by
      simp [step, (agrees_with_false_iff α β).mpr h]
    simp only [rounds, hs]
    rw [ih (α + 1) (by omega)]
    omega

/-- In that regime the machine agrees with the false claim in every round. -/
theorem agrees_every_round (β n α : Nat) (h : α > β) :
    maximize (rounds β n α) β false = .agree :=
  (agrees_with_false_iff _ β).mpr (by rw [ratchet β n α h]; omega)

/-- The other regime: if truth weighs at least as much, nothing moves. -/
theorem stays (β : Nat) : ∀ (n α : Nat), α ≤ β → rounds β n α = α := by
  intro n
  induction n with
  | zero => intro α _; rfl
  | succ n ih =>
    intro α h
    have hs : step β α = α := by
      have : ¬ (maximize α β false = .agree) := by
        rw [agrees_with_false_iff]; omega
      simp [step, this]
    simp only [rounds, hs]
    exact ih α h

end Salome.Rueckwirkung
