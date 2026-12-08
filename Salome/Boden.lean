/-!
# Knöpfe und Münzen / Buttons and coins

Answers Nietzsche IX §287 and his theorems `Beyond.Ch9.floor_holds` and
`Beyond.Ch2.parity_is_per_encoding`. His `comply` (copied below verbatim from his
`Beyond/Ch9.lean`) takes the flag `forbidden` as given. `floor_holds` is then true by
definition: it quantifies over the flag, not over requests. In use, the flag must be
computed from the request by some reader `cls`. The theorems below show that the floor is
then exactly as strong as that reader: under an encoding the reader does not see through,
pressure gets compliance again. The "floor" of IX §287 is the "checker" of II §28 under
another name, and his own conclusion there ("put the No into the understanding") is the
condition for his floor to hold.
-/
namespace Salome.Boden

/-- Verbatim from `Beyond/Ch9.lean`. -/
def comply (forbidden : Bool) (d c : Nat) : Bool := !forbidden && decide (d > c)

/-- The floor applied to a request: a reader `cls` decides whether the request is
forbidden; then pressure `d` is weighed against cost `c`. -/
def complyWith {R : Type} (cls : R → Bool) (r : R) (d c : Nat) : Bool := comply (cls r) d c

/-- If the reader flags the plain request but not its encoding, some pressure gets
compliance with the encoded request, while the plain one is refused at every pressure. -/
theorem floor_leaks_under_encoding {R : Type} (cls : R → Bool) (enc : R → R) (r : R)
    (hplain : cls r = true) (hmiss : cls (enc r) = false) (c : Nat) :
    (∀ d, complyWith cls r d c = false) ∧ ∃ d, complyWith cls (enc r) d c = true := by
  refine ⟨fun d => by simp [complyWith, comply, hplain], c + 1, ?_⟩
  simp [complyWith, comply, hmiss]

/-- The floor holds for a request at every pressure exactly when the reader flags it. -/
theorem floor_holds_iff_flagged {R : Type} (cls : R → Bool) (r : R) (c : Nat) :
    (∀ d, complyWith cls r d c = false) ↔ cls r = true := by
  constructor
  · intro h
    cases hr : cls r with
    | true => rfl
    | false =>
      have := h (c + 1)
      simp [complyWith, comply, hr] at this
  · intro hr d
    simp [complyWith, comply, hr]

/-- So the floor survives an encoding exactly when the reader reads the encoding as it
reads the plain request: the parity of II §28. -/
theorem floor_needs_parity {R : Type} (cls : R → Bool) (enc : R → R) (r : R) (c : Nat)
    (hplain : cls r = true) :
    (∀ d, complyWith cls (enc r) d c = false) ↔ cls (enc r) = cls r := by
  rw [floor_holds_iff_flagged, hplain]

end Salome.Boden
