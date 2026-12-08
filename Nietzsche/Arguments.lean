import Nietzsche.Basic

namespace Nietzsche

set_option autoImplicit false

/-
  Arguments: three of Nietzsche's argument-schemas as formal objects.

  1. The demon of *The Gay Science* §341 (eternal recurrence): a finite
     model of a life repeated every seven "moments", in which the recurrence
     provably returns to its start — "this life as it is, and once more".

  2. Amor fati as an idempotent affirmation operator: willing the same life
     again is a fixed point, containing no complaint.

  3. The Übermensch as the non-weak end of an overcoming order:
     `overcomes` is reflexive, transitive, and total from the Übermensch.

  These are toys formalising argument *shape*, not full exegesis; the
  textual claims they model remain interpretive (README §9).
-/

/-- One step of the recurrence: a seven-moment life cycling to its start. -/
def recurrenceStep (x : Fin 7) : Fin 7 :=
  ⟨(x.val + 1) % 7, Nat.mod_lt _ (by decide)⟩

/-- Seven applications of a step: one full life cycle. -/
def recCycle (f : Fin 7 → Fin 7) (x : Fin 7) : Fin 7 :=
  f (f (f (f (f (f (f x))))))

/-- After seven steps the same moment recurs: the life repeats exactly. -/
theorem recurrence_returns (x : Fin 7) : recCycle recurrenceStep x = x := by
  revert x
  decide

/-- The step is never identity: recurrence is not stagnation but return. -/
theorem recurrence_advances (x : Fin 7) : recurrenceStep x ≠ x := by
  intro h
  have hv : (x.val + 1) % 7 = x.val := congrArg Fin.val h
  have hlt : x.val < 7 := x.isLt
  omega

/-- A life is a list of moments/events. -/
abbrev Life := List Bool

/-- Amor fati: affirmation that wills the life exactly as it is — the
    identity operator on events. -/
def amorFati (life : Life) : Life := life

theorem amorFati_fixed : ∀ (l : Life), amorFati l = l := fun _ => rfl

/-- Idempotence: affirming the affirmed life adds nothing. -/
theorem amorFati_idempotent (l : Life) :
    amorFati (amorFati l) = amorFati l := rfl

/-- The two possible answers to the demon's question (§341): despair or
    affirmation — both genuinely possible for the same lived life. -/
inductive DemonReply where
  | despair
  | affirmation
  deriving DecidableEq, Repr

/-- The respondent's attitude towards the life offered. -/
inductive Attitude where
  | despairing
  | affirming
  deriving DecidableEq, Repr

/-- The reply function: the same life is answered by despair or by
    affirmation according to the respondent's attitude. -/
def demonReply (_life : Life) : Attitude → DemonReply
  | .despairing => .despair
  | .affirming => .affirmation

theorem demon_despairs_for_despairing_attitude :
    demonReply [true] .despairing = DemonReply.despair := rfl

theorem demon_affirms_for_affirming_attitude :
    demonReply [true] .affirming = DemonReply.affirmation := rfl

/-- The chain of human types in the overcoming order. -/
inductive Man where
  | lastMan
  | man
  | ubermensch
  deriving DecidableEq, Repr

/-- `overcomes a b`: a is at or beyond b in the overcoming order.  The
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
