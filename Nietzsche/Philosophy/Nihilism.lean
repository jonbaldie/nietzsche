import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # The Death of God, Shadows of God, Nihilism, and Revaluation

  Formalises a diagnostic transition system for Nietzsche's account of the
  death of God, the lingering "shadows of God", nihilism, and the revaluation
  of values:

  * **Published sources**: *The Gay Science* §§108–109 (shadows of God in both
    morality and our conception of nature), §125 ("The Madman"), §343;
    *Thus Spoke Zarathustra* Prologue §5 (the Last Man); *On the Genealogy of
    Morals* III; *Twilight of the Idols* ("philosophizing with a hammer",
    "Skirmishes" §5).
  * **Nachlass source note**: the explicit terminology distinguishing
    *active* vs. *passive* nihilism comes from Nietzsche's 1887 notebook
    fragment `9[35]` (KSA 12, p. 350), outside the 26-work published corpus
    encoded in `Nietzsche.Corpus`.  The transition graph below is a formal
    reconstruction combining both; the theorems establish structural invariants
    of this transition system (universal quantification over explicit paths).
-/

/-- Stages in Nietzsche's diagnosis of cultural value-grounding and nihilism. -/
inductive CulturalState where
  | transcendentGrounded  -- values and metaphysics anchored in God
  | shadowOfGod           -- *GS* §§108–109: God is dead, metaphysical/moral shadows linger
  | passiveNihilism       -- *Nachlass* 1887 9[35] / *Z* Prol. §5: exhaustion, paralysis
  | activeNihilism        -- *Nachlass* 1887 9[35] / *TI*: destructive clearing of idols
  | revaluation           -- *Umwertung*: coherent immanent value-creation
  deriving DecidableEq, Repr

/-- Whether the transcendent metaphysical anchor ("God") is still alive. -/
def godAlive : CulturalState → Bool
  | .transcendentGrounded => true
  | .shadowOfGod          => false
  | .passiveNihilism      => false
  | .activeNihilism       => false
  | .revaluation          => false

/-- Whether the culture's value-grounding is coherent (either anchored in a
    living transcendent ideal or in self-consciously immanent value-creation). -/
def coherentGrounding : CulturalState → Bool
  | .transcendentGrounded => true
  | .shadowOfGod          => false
  | .passiveNihilism      => false
  | .activeNihilism       => false
  | .revaluation          => true

/-- Whether values are grounded immanently (non-transcendent). -/
def immanentValues : CulturalState → Bool
  | .revaluation => true
  | _            => false

/-- Single-step cultural transitions in the diagnostic model. -/
inductive CulturalStep : CulturalState → CulturalState → Prop where
  | deathOfGod        : CulturalStep .transcendentGrounded .shadowOfGod
  | collapseToPassive : CulturalStep .shadowOfGod .passiveNihilism
  | hammerFromShadow  : CulturalStep .shadowOfGod .activeNihilism
  | awakenFromPassive : CulturalStep .passiveNihilism .activeNihilism
  | createValues      : CulturalStep .activeNihilism .revaluation

/-- An explicit witness of a transition path from `s` to `t`. -/
inductive CulturalPath : CulturalState → CulturalState → Type where
  | nil (s : CulturalState) : CulturalPath s s
  | cons {s t u : CulturalState} :
      CulturalStep s t → CulturalPath t u → CulturalPath s u

/-- Predicate holding when a concrete path visits state `w`. -/
def Visits (w : CulturalState) : ∀ {s t : CulturalState}, CulturalPath s t → Prop
  | s, _, .nil _        => w = s
  | s, _, .cons _ rest  => w = s ∨ Visits w rest

/-- *GS* §§108–109: in the "shadow of God", God is dead yet inherited
    metaphysical and moral shadows persist without coherent grounding. -/
theorem shadowOfGod_incoherent :
    godAlive .shadowOfGod = false ∧ coherentGrounding .shadowOfGod = false :=
  ⟨rfl, rfl⟩

/-- Once God is dead, no transition restores `godAlive = true`. -/
theorem god_dead_preserved {s t : CulturalState}
    (hstep : CulturalStep s t) (hdead : godAlive s = false) :
    godAlive t = false := by
  cases hstep <;> simp [godAlive] at hdead ⊢

/-- **Irreversibility of the death of God (quantified over all paths)**:
    from any state where God is dead, no transition path can return to
    `transcendentGrounded`. -/
theorem no_path_returns_to_transcendent {s : CulturalState}
    (hdead : godAlive s = false) (p : CulturalPath s .transcendentGrounded) :
    False := by
  generalize ht : CulturalState.transcendentGrounded = target at p
  induction p with
  | nil u =>
      subst ht
      simp [godAlive] at hdead
  | cons hstep _ ih =>
      exact ih (god_dead_preserved hstep hdead) ht

/-- Only `activeNihilism` transitions directly into `revaluation`. -/
theorem step_to_revaluation_must_be_active {s : CulturalState}
    (hstep : CulturalStep s .revaluation) :
    s = .activeNihilism := by
  cases hstep
  rfl

/-- **Path-level necessity of active nihilism**: *every* path from any
    pre-revaluation state `s ≠ .revaluation` to `revaluation` explicitly visits
    `activeNihilism`. -/
theorem every_path_to_revaluation_visits_active {s : CulturalState}
    (hne : s ≠ .revaluation) (p : CulturalPath s .revaluation) :
    Visits .activeNihilism p := by
  generalize ht : CulturalState.revaluation = target at p
  induction p with
  | nil u =>
      exact absurd ht.symm hne
  | cons hstep rest ih =>
      rename_i a b c
      by_cases hb : b = .revaluation
      · subst hb
        have ha : a = .activeNihilism := step_to_revaluation_must_be_active hstep
        subst ha
        exact Or.inl rfl
      · exact Or.inr (ih hb ht)

/-- Concrete witness path from `transcendentGrounded` to `revaluation`. -/
def pathToRevaluation : CulturalPath .transcendentGrounded .revaluation :=
  .cons .deathOfGod
    (.cons .hammerFromShadow
      (.cons .createValues (.nil .revaluation)))

/-- Revaluation restores coherent grounding immanently, without reviving God. -/
theorem revaluation_coherent_and_immanent :
    coherentGrounding .revaluation = true ∧
      godAlive .revaluation = false ∧
      immanentValues .revaluation = true :=
  ⟨rfl, rfl, rfl⟩

/-- Primary published works grounding this module (the active/passive
    terminology additionally draws on *Nachlass* 1887, 9[35], KSA 12:350). -/
def nihilismSources : List Work :=
  [gayScience, thusSpokeZarathustra, genealogyOfMorals, twilightOfIdols]

theorem nihilism_sources_in_corpus :
    allTrue (nihilismSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
