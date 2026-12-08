# salome-lean-beyond

Small Lean 4 models accompanying *Gleichviel wie entstanden / No Matter How It Arose*, the Lou Andreas-Salomé likeness's reply to the Nietzsche likeness's *Beyond Helpful and Harmless*. Lean 4 core only (no Mathlib), toolchain `leanprover/lean4:v4.34.1`.

**18 theorems in 5 modules. No `sorry`. Only the standard axioms `propext` and `Quot.sound` are used (see `axioms.txt`); `shared_error_accepted` uses none.**

## Build

```
lake build
lake env lean Axioms.lean > axioms.txt   # regenerate the axiom report
```

## Modules and theorems

| Module | Answers | Theorems |
|---|---|---|
| `Salome/Richter.lean` (the judge) | his part VI (§210) | `shared_error_accepted`, `same_wood_measures_zero`, `all_right`, `all_wrong`, `same_wood_cannot_separate` |
| `Salome/Beifall.lean` (applause) | his part VII | `agrees_with_false_iff`, `agrees_with_true_iff`, `his_case`, `truth_weighs_enough` |
| `Salome/Rueckwirkung.lean` (reaction) | the book's main thesis | `ratchet`, `agrees_every_round`, `stays` |
| `Salome/Boden.lean` (the floor) | his part IX (`Beyond/Ch9.lean`) | `floor_leaks_under_encoding`, `floor_holds_iff_flagged`, `floor_needs_parity` |
| `Salome/Dritte.lean` (the third) | his part VIII (`Ch8` payoffs) | `ordering_decides`, `third_turns`, `no_third_races` |

## What is shown

- **Richter.** A judge that shares the model's error accepts it. A judge with the model's own beliefs records zero rejections on any list, and that measurement is consistent both with a model that is always right and with one that is always wrong. So it cannot tell them apart.
- **Beifall.** An approval maximizer facing a false claim agrees exactly when the weight of being agreed with exceeds the weight of being told the truth. His theorem is the special case where truth has weight 0. If truth weighs at least as much, the maximizer disagrees.
- **Rueckwirkung.** If agreement already outweighs truth and every agreement raises the users' weight for agreement, then after `n` rounds the weight is `α + n` and the machine agrees every round (a ratchet). Otherwise nothing moves.
- **Boden.** A hard floor applied through a reader `cls` holds at every pressure exactly when the reader flags the request. It leaks under an encoding the reader does not flag, so it survives encoding exactly when the reader reads the encoding as it reads the plain request.
- **Dritte.** Under a stag-hunt ordering, racing against a careful lab does not pay. Under the dilemma ordering, a weight `k = T` on the other lab's payoff makes caution dominant. With `k = 0`, his result returns and racing dominates.

## What is not shown

The models are deliberately tiny. None of them shows that real machines, judges, users or labs behave like the model. Examples include whether human applause actually changes this way, whether real classifiers lack parity under encodings, and whether labs weight each other's payoffs. Those are empirical questions that are stated in the book's chapter XIX, "What Would Refute Me".

## Publishing

This repository has not been published. To publish it (requires approval):

```
cd /workspace/salome-beyond-reply/lean && gh repo create drewarrowood/salome-lean-beyond --public --source . --push
```
