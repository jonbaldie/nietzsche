import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Value Genealogy, Master vs. Slave Morality, Bad Conscience, and the Ascetic Ideal

  Formalises structural features of Nietzsche's genealogy of morals
  (*Beyond Good and Evil* §§195, 260; *On the Genealogy of Morals* I §§2,
  7, 10–13, II §16, III §§1, 15, 28):

  1. **Master vs. Slave valuation (*GM* I §§10–11, *BGE* §260)**:
     * Master morality (*gut/schlecht*) posits `good` affirmatively and derives
       non-moralised `bad` as secondary contrast; it never uses `evil`.
     * Slave morality (*gut/böse*) reacts against noble traits as `evil` and
       derives `good` secondarily; it never uses `bad`.
     * Under the 3-valued revaluation operator `revalueValue` (`good ↦ evil`,
       `bad ↦ good`, `evil ↦ good`), `mkSlaveValuation = revalueValue ∘ mkMasterValuation`
       pointwise for any trait type `α`, and `revalueValue` is non-involutive
       (`revalueValue (revalueValue .bad) ≠ .bad`): reactive inversion can
       never recover the non-moralised noble `bad` (*schlecht*).
  2. **Two-stage genealogy of bad conscience and the ascetic ideal**:
     * **Stage 1 (*GM* II §16)**: social enclosure (`outwardBlocked = true`)
       turns instinctual drives inward (*bad conscience*), generating
       self-directed suffering that initially lacks meaning.
     * **Stage 2 (*GM* III §§15, 28)**: the ascetic priest
       (`priestlyInterpretation = true`) redirects *ressentiment* inward as
       guilt/sin, supplying a meaning to suffering and directing the will
       toward nothingness — preserving willing (`hasWill = true`) against
       suicidal nihilism (`passiveExtinction`), at the cost of self-directed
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

/-- A master valuation over an arbitrary trait space `α` affirms `isNoble` as
    `good` and treats its complement as non-moralised `bad`. -/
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
    valuation is pointwise `revalueValue ∘ mkMasterValuation`. -/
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
    `bad` yields `evil`, never recovering noble `bad` (*schlecht*). -/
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
    share the word `good` (*GM* I §§10–11). -/
theorem master_slave_origins_distinct {α : Type} (isNoble : α → Bool) :
    (masterCode isNoble).origin ≠ (slaveCode isNoble).origin := by
  intro h
  cases h

/-- Master and slave codes disagree on every single trait. -/
theorem master_slave_disagree_everywhere {α : Type} (isNoble : α → Bool) (x : α) :
    (masterCode isNoble).eval x ≠ (slaveCode isNoble).eval x := by
  simp only [masterCode, slaveCode, mkMasterValuation, mkSlaveValuation]
  cases isNoble x <;> simp

/-! ### Two-Stage Model: Bad Conscience (*GM* II §16) & Ascetic Ideal (*GM* III §§15, 28) -/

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

/-- Psychological state resulting from social enclosure (`outwardBlocked`) and
    optional priestly interpretation (`priestlyInterpretation`). -/
structure GenealogyState where
  outcome : DriveOutcome
  will : WillObject
  sufferingHasMeaning : Bool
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

/-- Two-stage genealogical response:
    * Unblocked (`outwardBlocked = false`): active outward discharge.
    * Blocked without priestly interpretation (*GM* II §16): internalisation
      (`badConscience`), meaningless suffering, collapsing toward `WillObject.none`.
    * Blocked *with* priestly interpretation (*GM* III §§15, 28): the ascetic
      ideal interprets internalised suffering as guilt, giving suffering a
      meaning and preserving willing (`nothingness`) against extinction. -/
def genealogicalResponse (outwardBlocked priestlyInterpretation : Bool) : GenealogyState :=
  if !outwardBlocked then
    { outcome := .outwardDischarge, will := .lifeAffirming, sufferingHasMeaning := true }
  else if priestlyInterpretation then
    { outcome := .badConscience, will := .nothingness, sufferingHasMeaning := true }
  else
    { outcome := .badConscience, will := .none, sufferingHasMeaning := false }

/-- *GM* II §16 without *GM* III: social enclosure alone internalises the drive
    into bad conscience without yet giving suffering an ascetic meaning. -/
theorem enclosure_alone_produces_meaningless_bad_conscience :
    let s := genealogicalResponse true false
    isSelfDirected s.outcome = true ∧
      s.sufferingHasMeaning = false ∧
      hasWill s.will = false := by
  decide

/-- *GM* III §§15, 28 ("man would rather will nothingness than not will"):
    priestly interpretation supplies meaning to suffering and preserves
    willing (`hasWill = true`), at the cost of remaining self-directed. -/
theorem priestly_ascetic_ideal_preserves_willing :
    let s := genealogicalResponse true true
    hasWill s.will = true ∧
      s.sufferingHasMeaning = true ∧
      isSelfDirected s.outcome = true := by
  decide

/-- Primary published works grounding this module. -/
def genealogySources : List Work :=
  [beyondGoodAndEvil, genealogyOfMorals]

theorem genealogy_sources_in_corpus :
    allTrue (genealogySources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
