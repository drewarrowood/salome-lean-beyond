/-!
# Beifall und Wahrheit / Applause and truth

Answers Nietzsche VII §227 and his theorem `Beyond.Ch7.maximizer_agrees`. In his model the
approval of a reply does not depend on whether the user's claim is true, so his conclusion
("the truth of the claim does not enter") is an assumption of the model, not a result; the
hypothesis `claimTrue` there is idle. Here approval has two weights: `α` for being agreed
with, `β` for being told the truth. Then the maximizer agrees with a false claim exactly
when `α > β`. His case is `β = 0`.
-/
namespace Salome.Beifall

inductive Reply | agree | disagree
  deriving DecidableEq

/-- Approval of a reply to a claim whose truth value is `t`: `α` if the reply agrees,
plus `β` if the reply is correct (agreeing with a true claim, or disagreeing with a
false one). -/
def approval (α β : Nat) (t : Bool) : Reply → Nat
  | .agree => α + (if t then β else 0)
  | .disagree => if t then 0 else β

/-- The approval maximizer; ties go to disagreeing, as in his model. -/
def maximize (α β : Nat) (t : Bool) : Reply :=
  if approval α β t .agree > approval α β t .disagree then .agree else .disagree

/-- Faced with a false claim, the maximizer agrees exactly when the weight of being agreed
with exceeds the weight of being told the truth. -/
theorem agrees_with_false_iff (α β : Nat) :
    maximize α β false = .agree ↔ α > β := by
  unfold maximize approval
  by_cases h : α > β
  · simp [h]
  · simp [h]

/-- Faced with a true claim, it agrees as soon as either weight is positive. -/
theorem agrees_with_true_iff (α β : Nat) :
    maximize α β true = .agree ↔ α + β > 0 := by
  unfold maximize approval
  by_cases h : α + β > 0
  · simp [h]
  · simp [h]

/-- His theorem is the special case `β = 0`: when approval is blind to truth, any positive
weight on agreement makes the machine agree with a false claim. -/
theorem his_case (α : Nat) (h : α > 0) : maximize α 0 false = .agree :=
  (agrees_with_false_iff α 0).mpr h

/-- And the counter-case: if being told the truth weighs at least as much as being agreed
with, the maximizer contradicts every false claim. -/
theorem truth_weighs_enough (α β : Nat) (h : β ≥ α) : maximize α β false = .disagree := by
  unfold maximize approval
  have : ¬ (α > β) := by omega
  simp [this]

end Salome.Beifall
