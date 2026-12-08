import Nietzsche.Basic
import Nietzsche.Philosophy.EternalRecurrence

namespace Nietzsche

set_option autoImplicit false

/-!
  Arguments: concrete instantiations of the formalised eternal-recurrence and
  *amor fati* models from `Nietzsche.Philosophy.EternalRecurrence`, plus the
  three-step overcoming preorder from *Also sprach Zarathustra*.

  For the general polymorphic/inductive theorems (`∀ n > 0` periodicity,
  sequence-preserving `LifeHistory` recurrence, and the three-way separation
  of *amor fati*, resignation, and concealment), see
  `Nietzsche.Philosophy.EternalRecurrence`.
-/

/-- Concrete 7-moment cycle: instantiates `Philosophy.cycleStep 7`. -/
abbrev recurrenceStep (x : Fin 7) : Fin 7 :=
  Philosophy.cycleStep 7 (by decide) x

/-- Seven applications of `recurrenceStep`: one full life cycle. -/
abbrev recCycle (x : Fin 7) : Fin 7 :=
  Philosophy.iter recurrenceStep 7 x

/-- After seven steps the same moment recurs (instantiating the general
    `∀ n > 0` theorem `Philosophy.recurrence_after_period`). -/
theorem recurrence_returns (x : Fin 7) : recCycle x = x :=
  Philosophy.recurrence_after_period 7 (by decide) x

/-- Each step in the 7-cycle genuinely advances (instantiating
    `Philosophy.cycleStep_ne_self`). -/
theorem recurrence_advances (x : Fin 7) : recurrenceStep x ≠ x :=
  Philosophy.cycleStep_ne_self 7 (by decide) x

/-- A sample mixed life containing both necessary suffering and joy. -/
def sampleLife : Philosophy.LifeHistory :=
  [ { valence := .joy,       necessary := true }
  , { valence := .suffering, necessary := true }
  , { valence := .neutral,   necessary := false } ]

theorem sampleLife_nonempty : sampleLife.length > 0 := by decide

/-- *Amor fati* passes the sequence-indexed demon's test on `sampleLife`. -/
theorem sampleLife_amorFati_passes :
    Philosophy.PassesDemonTest .amorFati sampleLife sampleLife_nonempty :=
  Philosophy.amorFati_passes_demon_test sampleLife sampleLife_nonempty

/-- Selective hedonism fails the demon's test infinitely often on `sampleLife`
    (specifically at every return of its suffering moment at index 1). -/
theorem sampleLife_selective_fails_infinitely_often :
    ∀ k : Nat,
      Philosophy.affirmsMoment .selective
        (Philosophy.recurringAt sampleLife sampleLife_nonempty (1 + k * sampleLife.length)) =
        false :=
  Philosophy.selective_fails_infinitely_often sampleLife sampleLife_nonempty
    ⟨1, by decide⟩ rfl

/-- The chain of human types in the overcoming order (*Zarathustra* Prologue). -/
inductive Man where
  | lastMan
  | man
  | ubermensch
  deriving DecidableEq, Repr

/-- `overcomes a b`: `a` is at or beyond `b` in the overcoming order.  The
    Übermensch overcomes every type; the Last Man overcomes only himself. -/
def overcomes : Man → Man → Bool
  | .lastMan, .lastMan => true
  | .lastMan, .man => false
  | .lastMan, .ubermensch => false
  | .man, .lastMan => true
  | .man, .man => true
  | .man, .ubermensch => false
  | .ubermensch, .lastMan => true
  | .ubermensch, .man => true
  | .ubermensch, .ubermensch => true

/-- Reflexivity: every type is at least itself. -/
theorem overcomes_refl (m : Man) : overcomes m m = true := by
  cases m <;> rfl

/-- Transitivity: overcoming chains compose. -/
theorem overcomes_trans (a b c : Man) :
    overcomes a b = true → overcomes b c = true → overcomes a c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- The Übermensch overcomes every human type. -/
theorem ubermensch_overcomes_all (m : Man) :
    overcomes Man.ubermensch m = true := by
  cases m <;> rfl

/-- The Last Man overcomes no one but himself. -/
theorem lastman_overcomes_only_self :
    overcomes Man.lastMan Man.man = false ∧
      overcomes Man.lastMan Man.ubermensch = false := by
  decide

end Nietzsche
