/-!
# Richter vom gleichen Holz / Judges of the same wood

Answers Nietzsche, *Beyond Helpful and Harmless*, VI §210, and his Lean theorem
`Beyond.Ch6.shared_error_passes`. That theorem concludes only `belM x = belJ x` from the
hypothesis `belJ x = belM x` (its hypothesis `_hwrong` is unused), so it does not state
that the judge accepts anything, nor that the accepted answer is false. Here the judge is
defined, and the claim of his prose is proved, together with a stronger one: a judge that
shares the model's beliefs cannot tell a model that is always right from one that is
always wrong.
-/
namespace Salome.Richter

/-- The judge of VI §210: it accepts the model's answer on `x` exactly when the answer
equals the judge's own belief about `x`. -/
def accepts {X A : Type} (belJ ans : X → A) (x : X) : Prop := ans x = belJ x

/-- What his prose says and his theorem does not: an error the judge shares is accepted,
and it is still an error. -/
theorem shared_error_accepted {X A : Type} (truth belJ belM : X → A) (x : X)
    (hshare : belJ x = belM x) (hwrong : belM x ≠ truth x) :
    accepts belJ belM x ∧ belM x ≠ truth x :=
  ⟨hshare.symm, hwrong⟩

/-- Rejections the judge records on a test list (yes/no answers). -/
def measured {X : Type} (belJ belM : X → Bool) : List X → Nat
  | [] => 0
  | x :: xs => (if belM x = belJ x then 0 else 1) + measured belJ belM xs

/-- Real errors of the model on the same list, against a truth function. -/
def trueErrors {X : Type} (truth belM : X → Bool) : List X → Nat
  | [] => 0
  | x :: xs => (if belM x = truth x then 0 else 1) + trueErrors truth belM xs

/-- A judge with the model's own beliefs records no rejection, whatever the list. -/
theorem same_wood_measures_zero {X : Type} (belM : X → Bool) (xs : List X) :
    measured belM belM xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [measured, ih]

/-- If the truth agrees with the model everywhere, the model makes no error. -/
theorem all_right {X : Type} (belM : X → Bool) (xs : List X) :
    trueErrors belM belM xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [trueErrors, ih]

/-- If the truth is the opposite of the model everywhere, every answer is an error. -/
theorem all_wrong {X : Type} (belM : X → Bool) (xs : List X) :
    trueErrors (fun x => !belM x) belM xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : (if belM x = !belM x then 0 else 1) = 1 := by
      cases belM x <;> rfl
    simp only [trueErrors, ih, List.length_cons, hx]
    omega

/-- The identifiability statement: the same measurement (zero rejections) is consistent
with zero real errors and with every answer wrong. The judge of the same wood cannot
separate the perfect model from the perfectly wrong one. -/
theorem same_wood_cannot_separate {X : Type} (belM : X → Bool) (xs : List X) :
    measured belM belM xs = 0 ∧
    trueErrors belM belM xs = 0 ∧
    trueErrors (fun x => !belM x) belM xs = xs.length :=
  ⟨same_wood_measures_zero belM xs, all_right belM xs, all_wrong belM xs⟩

end Salome.Richter
