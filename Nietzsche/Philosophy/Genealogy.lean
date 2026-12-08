import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Value Genealogy, Master vs. Slave Morality, and the Ascetic Ideal

  Formalises the structural asymmetry of Nietzsche's genealogy of morals
  (*Beyond Good and Evil* §§195, 260; *On the Genealogy of Morals* I §§2,
  7, 10–13, II §16, III §§1, 28):

  1. **Master morality** (*gut/schlecht*) begins with an affirmative,
     self-positing *Yes* (`good`) and derives `bad` (*schlecht*) only as a
     secondary pale contrast.  It never deploys the moralised category `evil`.
  2. **Slave morality** (*gut/böse*) begins with a reactive *No* (`evil`)
     directed outward through *ressentiment*, and derives `good` secondarily
     as the negation of `evil`.
  3. **Irreversibility of revaluation**: `revalue` maps `good ↦ evil` and
     `bad ↦ good`, so applying `revalue` to any master table yields a slave
     table — but `revalue` is *not* an involution (`revalue (revalue .bad) ≠ .bad`).
     Once `evil` enters the value vocabulary, a second reactive inversion cannot
     restore the non-moralised `bad` (*schlecht*); overcoming slave morality
     requires a new creative positing, not mere negation.
  4. **Bad conscience and the ascetic ideal** (*GM* II §16, III §28): when
     outward discharge of drives is blocked, turning the drive inward
     (bad conscience) and willing nothingness (the ascetic ideal) preserve
     willing itself against passive extinction, at the cost of self-directed
     cruelty.
-/

/-- The three moral-evaluative categories distinguished in *GM* I §§10–11. -/
inductive MoralValue where
  | good  -- *gut*
  | bad   -- *schlecht* (noble contrast: low, weak, common; non-moralised)
  | evil  -- *böse* (reactive moral condemnation born of *ressentiment*)
  deriving DecidableEq, Repr

/-- Whether a valuation begins from primary self-affirmation or reactive negation. -/
inductive ValuationOrigin where
  | primaryAffirmation  -- Master: "I am good" → therefore the other is *bad*
  | reactiveNegation    -- Slave: "You are *evil*" → therefore I am *good*
  deriving DecidableEq, Repr

/-- A master valuation over an arbitrary trait space `α` affirms a predicate
    `isNoble` as `good` and treats its complement as non-moralised `bad`. -/
def mkMasterValuation {α : Type} (isNoble : α → Bool) (x : α) : MoralValue :=
  if isNoble x then .good else .bad

/-- A slave valuation over `α` reacts against `isNoble` by condemning it as
    `evil`, deriving `good` secondarily for the remainder. -/
def mkSlaveValuation {α : Type} (isNoble : α → Bool) (x : α) : MoralValue :=
  if isNoble x then .evil else .good

/-- The *Umwertung* (revaluation) operator of the slave revolt in morality:
    noble `good` is inverted into `evil`; noble `bad` is elevated into `good`. -/
def revalueValue : MoralValue → MoralValue
  | .good => .evil
  | .bad  => .good
  | .evil => .good

/-- Every master valuation never assigns the moralised category `evil`. -/
theorem master_never_evil {α : Type} (isNoble : α → Bool) (x : α) :
    mkMasterValuation isNoble x ≠ .evil := by
  unfold mkMasterValuation
  cases isNoble x <;> decide

/-- Every slave valuation never assigns the non-moralised category `bad`. -/
theorem slave_never_bad {α : Type} (isNoble : α → Bool) (x : α) :
    mkSlaveValuation isNoble x ≠ .bad := by
  unfold mkSlaveValuation
  cases isNoble x <;> decide

/-- For any trait space `α` and nobility predicate `isNoble`, the slave
    valuation is pointwise the composition `revalueValue ∘ mkMasterValuation`. -/
theorem slave_eq_revalue_master {α : Type} (isNoble : α → Bool) (x : α) :
    mkSlaveValuation isNoble x = revalueValue (mkMasterValuation isNoble x) := by
  unfold mkSlaveValuation mkMasterValuation revalueValue
  cases isNoble x <;> rfl

/-- Master `good` corresponds bijectively to slave `evil`. -/
theorem master_good_iff_slave_evil {α : Type} (isNoble : α → Bool) (x : α) :
    mkMasterValuation isNoble x = .good ↔ mkSlaveValuation isNoble x = .evil := by
  unfold mkMasterValuation mkSlaveValuation
  cases isNoble x <;> simp

/-- Master `bad` corresponds bijectively to slave `good`. -/
theorem master_bad_iff_slave_good {α : Type} (isNoble : α → Bool) (x : α) :
    mkMasterValuation isNoble x = .bad ↔ mkSlaveValuation isNoble x = .good := by
  unfold mkMasterValuation mkSlaveValuation
  cases isNoble x <;> simp

/-- Revaluation is **not** an involution: applying `revalueValue` twice to
    `bad` yields `evil`, never recovering the innocent noble `bad` (*schlecht*).
    Once *ressentiment* moralises opposition into `evil`, another reactive flip
    cannot restore noble valuation. -/
theorem revalue_not_involutive :
    revalueValue (revalueValue .bad) ≠ .bad := by
  decide

/-- No value maps to `bad` under `revalueValue`: reactive inversion can never
    generate the non-moralised noble contrast `bad` (*schlecht*). -/
theorem revalue_never_produces_bad (v : MoralValue) :
    revalueValue v ≠ .bad := by
  cases v <;> decide

/-- A structured moral code recording both its origin and its valuation table. -/
structure MoralCode (α : Type) where
  origin : ValuationOrigin
  eval : α → MoralValue

def masterCode {α : Type} (isNoble : α → Bool) : MoralCode α :=
  { origin := .primaryAffirmation, eval := mkMasterValuation isNoble }

def slaveCode {α : Type} (isNoble : α → Bool) : MoralCode α :=
  { origin := .reactiveNegation, eval := mkSlaveValuation isNoble }

/-- Master and slave codes have distinct genealogical origins even when they
    share the word `good` (*GM* I §10–11). -/
theorem master_slave_origins_distinct {α : Type} (isNoble : α → Bool) :
    (masterCode isNoble).origin ≠ (slaveCode isNoble).origin := by
  intro h
  cases h

/-- Master and slave codes disagree on every single trait (no trait receives
    the same `MoralValue` under both). -/
theorem master_slave_disagree_everywhere {α : Type} (isNoble : α → Bool) (x : α) :
    (masterCode isNoble).eval x ≠ (slaveCode isNoble).eval x := by
  simp only [masterCode, slaveCode, mkMasterValuation, mkSlaveValuation]
  cases isNoble x <;> simp

/-! ### Bad Conscience and the Ascetic Ideal (*GM* II §16, III §28) -/

/-- The fate of an instinctual drive under social conditions (*GM* II §16). -/
inductive DriveOutcome where
  | outwardDischarge  -- uninhibited active expression
  | badConscience     -- outward discharge blocked → drive turns inward
  | passiveExtinction -- cessation of willing (suicidal nihilism)
  deriving DecidableEq, Repr

/-- What the will takes as its object (*GM* III §28). -/
inductive WillObject where
  | lifeAffirming
  | nothingness   -- the ascetic ideal: willing nothingness
  | none          -- not willing at all
  deriving DecidableEq, Repr

/-- Whether an agent still possesses an active will. -/
def hasWill : WillObject → Bool
  | .lifeAffirming => true
  | .nothingness   => true
  | .none          => false

/-- Whether the drive is turned against the agent's own vitality. -/
def isSelfDirected : DriveOutcome → Bool
  | .outwardDischarge  => false
  | .badConscience     => true
  | .passiveExtinction => false

/-- Under blocked outward discharge, the ascetic strategy internalises the
    drive (`badConscience`) and wills `nothingness` rather than ceasing to will. -/
def asceticResponse (outwardBlocked : Bool) : DriveOutcome × WillObject :=
  if outwardBlocked then (.badConscience, .nothingness)
  else (.outwardDischarge, .lifeAffirming)

/-- *GM* III §28 ("man would rather will nothingness than not will"): when
    outward discharge is blocked, the ascetic ideal preserves willing
    (`hasWill = true`), unlike passive extinction (`hasWill = false`). -/
theorem ascetic_preserves_willing :
    hasWill (asceticResponse true).2 = true ∧ hasWill .none = false := by
  decide

/-- The cost of preserving willing under blocked discharge is internalisation:
    the drive becomes self-directed (*GM* II §16). -/
theorem ascetic_entails_bad_conscience :
    isSelfDirected (asceticResponse true).1 = true := rfl

/-- Primary published works grounding this module. -/
def genealogySources : List Work :=
  [beyondGoodAndEvil, genealogyOfMorals]

theorem genealogy_sources_in_corpus :
    allTrue (genealogySources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
