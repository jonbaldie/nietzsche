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
       (`revalueValue (revalueValue .bad) ≠ .bad`).
  2. **State-transition model of Bad Conscience (*GM* II §16) and Priestly
     Redirection / the Ascetic Ideal (*GM* III §§15, 28)**:
     * Starting from `activeOutward` (outwardly discharging instincts), social
       enclosure (`encloseInSociety`, *GM* II §16) turns active instincts
       *inward* (bad conscience: instincts keep acting inward, `hasWill = true`,
       while suffering lacks a meaning).
     * From that enclosed state, two distinct transitions branch (*GM* III §28):
       - `collapseToExtinction` (uninterpreted suffering collapses into
         suicidal nihilism: `will := .extinguished`, `hasWill = false`);
       - `priestlyRedirection` (*GM* III §§15, 28: the ascetic priest redirects
         *ressentiment* inward as guilt/sin, supplying meaning to suffering and
         **preserving** `hasWill = true` as `WillObject.nothingness` across the
         transition!).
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

/-! ### Transition Model: Bad Conscience (*GM* II §16) & Priestly Redirection (*GM* III §§15, 28) -/

/-- Direction of instinctual discharge (*GM* II §16). -/
inductive DriveDirection where
  | outward  -- uninhibited active discharge
  | inward   -- internalised under social enclosure (bad conscience)
  deriving DecidableEq, Repr

/-- Target of *ressentiment* (*GM* III §15). -/
inductive RessentimentTarget where
  | none         -- no ressentiment
  | external     -- directed outward at the noble/other
  | selfAsGuilt  -- redirected inward by the ascetic priest ("you yourself are to blame")
  deriving DecidableEq, Repr

/-- What the will takes as its object (*GM* II §16, III §28). -/
inductive WillObject where
  | lifeAffirming  -- outward creative willing
  | activeInward   -- blocked instincts still actively discharging inward (*GM* II §16)
  | nothingness    -- the ascetic ideal: willing nothingness (*GM* III §28)
  | extinguished   -- suicidal nihilism: cessation of willing
  deriving DecidableEq, Repr

/-- Psychological state across the *GM* II–III genealogy. -/
structure GenealogyState where
  direction : DriveDirection
  ressentiment : RessentimentTarget
  sufferingHasMeaning : Bool
  will : WillObject
  deriving DecidableEq, Repr

/-- Whether an agent still possesses an active will. -/
def hasWill : WillObject → Bool
  | .lifeAffirming => true
  | .activeInward  => true
  | .nothingness   => true
  | .extinguished  => false

/-- Initial active state prior to social enclosure. -/
def activeOutward : GenealogyState :=
  { direction := .outward
    ressentiment := .none
    sufferingHasMeaning := true
    will := .lifeAffirming }

/-- **Transition 1 (*GM* II §16 — Social Enclosure / Bad Conscience)**:
    outward discharge is blocked, so active instincts turn *inward* and
    continue to act (`activeInward`), generating uninterpreted suffering and
    externalised *ressentiment*. -/
def encloseInSociety (s : GenealogyState) : GenealogyState :=
  { s with
    direction := .inward
    ressentiment := .external
    sufferingHasMeaning := false
    will := .activeInward }

/-- **Transition 2a (*GM* III §28 — Uninterpreted Collapse)**:
    without a meaning for suffering, the enclosed will collapses into suicidal
    nihilism (`extinguished`). -/
def collapseWithoutMeaning (s : GenealogyState) : GenealogyState :=
  if s.sufferingHasMeaning then s else { s with will := .extinguished }

/-- **Transition 2b (*GM* III §§15, 28 — Priestly Redirection / Ascetic Ideal)**:
    the ascetic priest redirects *existing* external *ressentiment* inward as
    guilt/sin (`selfAsGuilt`) for an agent who still possesses an active will
    (`hasWill s.will = true`), supplying meaning to suffering and preserving
    willing as `nothingness`.  It cannot resurrect an already extinguished will
    or invent guilt when no external *ressentiment* is present. -/
def priestlyRedirection (s : GenealogyState) : GenealogyState :=
  if hasWill s.will && decide (s.ressentiment = .external) then
    { s with
      ressentiment := .selfAsGuilt
      sufferingHasMeaning := true
      will := .nothingness }
  else
    s

/-- *GM* II §16: social enclosure turns instincts inward while preserving
    active willing (`activeInward`), leaving suffering uninterpreted. -/
theorem enclosure_internalises_while_instincts_still_act :
    let s := encloseInSociety activeOutward
    s.direction = .inward ∧ hasWill s.will = true ∧ s.sufferingHasMeaning = false := by
  decide

/-- *GM* III §§15, 28: for *any* state `s` with an active will and external
    *ressentiment*, priestly redirection preserves `hasWill` across the
    transition, supplies meaning to suffering, and redirects *ressentiment*
    inward as guilt. -/
theorem priestly_redirection_preserves_willing (s : GenealogyState)
    (hwill : hasWill s.will = true) (hress : s.ressentiment = .external) :
    hasWill (priestlyRedirection s).will = true ∧
      (priestlyRedirection s).sufferingHasMeaning = true ∧
      (priestlyRedirection s).ressentiment = .selfAsGuilt := by
  unfold priestlyRedirection
  rw [hwill, hress]
  simp [hasWill]

/-- Priestly redirection cannot resurrect an extinguished will: once collapse
    has extinguished willing, `priestlyRedirection` is a no-op and `hasWill`
    remains `false`. -/
theorem priestly_redirection_cannot_revive_extinguished (s : GenealogyState)
    (hext : s.will = .extinguished) :
    priestlyRedirection s = s ∧ hasWill (priestlyRedirection s).will = false := by
  unfold priestlyRedirection
  simp [hasWill, hext]

/-- Priestly redirection requires existing external *ressentiment* (*GM* III §15):
    it does not invent guilt from a state with `ressentiment = .none`. -/
theorem priestly_redirection_requires_ressentiment (s : GenealogyState)
    (hnone : s.ressentiment = .none) :
    priestlyRedirection s = s := by
  unfold priestlyRedirection
  rw [hnone]
  simp

/-- **Contrast (*GM* III §28 — "man would rather will nothingness than not
    will")**: from the enclosed bad-conscience state,
    * `collapseWithoutMeaning` extinguishes willing irreversibly (even
      subsequent `priestlyRedirection` cannot revive it), whereas
    * `priestlyRedirection` applied *before* collapse preserves willing and
      averts subsequent collapse (`collapseWithoutMeaning` becomes a no-op). -/
theorem ascetic_ideal_averts_collapse :
    let enclosed := encloseInSociety activeOutward
    hasWill enclosed.will = true ∧
      hasWill (collapseWithoutMeaning enclosed).will = false ∧
      hasWill (priestlyRedirection (collapseWithoutMeaning enclosed)).will = false ∧
      hasWill (priestlyRedirection enclosed).will = true ∧
      collapseWithoutMeaning (priestlyRedirection enclosed) = priestlyRedirection enclosed := by
  decide

/-- Primary published works grounding this module. -/
def genealogySources : List Work :=
  [beyondGoodAndEvil, genealogyOfMorals]

theorem genealogy_sources_in_corpus :
    allTrue (genealogySources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
