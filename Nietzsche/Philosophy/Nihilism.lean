import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # The Death of God, Shadows of God, Nihilism, and Revaluation

  Formalises Nietzsche's diagnosis of European nihilism and the passage from
  transcendent grounding to immanent value-creation (*The Gay Science* §§108,
  125, 343; *Thus Spoke Zarathustra* Prologue §5; *On the Genealogy of Morals*
  III; *Twilight of the Idols* "Skirmishes of an Untimely Man" §5):

  1. **States of cultural value-grounding**:
     * `transcendentGrounded` — values anchored in God / a supersensible ideal;
     * `shadowOfGod` (*GS* §108) — God is dead, yet inherited Christian morality
       persists without its metaphysical ground;
     * `passiveNihilism` — collapse of transcendent meaning into exhaustion
       and the paralysis of the Last Man;
     * `activeNihilism` — destructive clearing of hollowed-out idols
       ("philosophizing with a hammer");
     * `revaluation` (*Umwertung aller Werte*) — creation of coherent,
       immanent, life-affirming values.
  2. **Structural theorems**:
     * `shadowOfGod` is incoherent (God is dead, yet grounding is not restored);
     * Once God is dead, `transcendentGrounded` is **unreachable** (irreversibility);
     * Every path from any pre-revaluation state to `revaluation` must pass
       through `activeNihilism` (old idols must be cleared before new tables
       of values are created);
     * `revaluation` restores coherent grounding immanently without reviving God.
-/

/-- Stages in Nietzsche's diagnosis of cultural value-grounding and nihilism. -/
inductive CulturalState where
  | transcendentGrounded  -- values grounded in God / transcendent ideal
  | shadowOfGod           -- *GS* §108: God is dead, inherited morality lingers ungrounded
  | passiveNihilism       -- exhaustion, Last Man, paralysis
  | activeNihilism        -- destructive clearing of hollowed-out idols
  | revaluation           -- *Umwertung*: coherent immanent value-creation
  deriving DecidableEq, Repr

/-- Whether the transcendent metaphysical anchor ("God") is still alive. -/
def godAlive : CulturalState → Bool
  | .transcendentGrounded => true
  | .shadowOfGod          => false
  | .passiveNihilism      => false
  | .activeNihilism       => false
  | .revaluation          => false

/-- Whether the culture's values are coherently grounded (either in a living
    transcendent ideal or in self-consciously immanent value-creation). -/
def coherentGrounding : CulturalState → Bool
  | .transcendentGrounded => true
  | .shadowOfGod          => false
  | .passiveNihilism      => false
  | .activeNihilism       => false
  | .revaluation          => true

/-- Whether values are grounded immanently (life-affirming, non-transcendent). -/
def immanentValues : CulturalState → Bool
  | .revaluation => true
  | _            => false

/-- Single-step cultural transitions in Nietzsche's historical-conceptual arc. -/
inductive CulturalStep : CulturalState → CulturalState → Prop where
  | deathOfGod        : CulturalStep .transcendentGrounded .shadowOfGod
  | collapseToPassive : CulturalStep .shadowOfGod .passiveNihilism
  | hammerFromShadow  : CulturalStep .shadowOfGod .activeNihilism
  | awakenFromPassive : CulturalStep .passiveNihilism .activeNihilism
  | createValues      : CulturalStep .activeNihilism .revaluation

/-- Reflexive-transitive closure of `CulturalStep`. -/
inductive Reachable : CulturalState → CulturalState → Prop where
  | refl (s : CulturalState) : Reachable s s
  | step {s t u : CulturalState} : CulturalStep s t → Reachable t u → Reachable s u

/-- *GS* §108 / *TI* "Skirmishes" §5: the "shadow of God" is incoherent — God
    is dead, yet coherent grounding has not been re-established. -/
theorem shadowOfGod_incoherent :
    godAlive .shadowOfGod = false ∧ coherentGrounding .shadowOfGod = false :=
  ⟨rfl, rfl⟩

/-- Once God is dead, no cultural transition restores `godAlive = true`. -/
theorem god_dead_preserved {s t : CulturalState}
    (hstep : CulturalStep s t) (hdead : godAlive s = false) :
    godAlive t = false := by
  cases hstep <;> simp [godAlive] at hdead ⊢

/-- **Irreversibility of the death of God**: from any state where God is dead,
    `transcendentGrounded` is unreachable. -/
theorem no_return_to_transcendent {s : CulturalState}
    (hdead : godAlive s = false) :
    ¬ Reachable s .transcendentGrounded := by
  intro hreach
  generalize ht : CulturalState.transcendentGrounded = target at hreach
  induction hreach with
  | refl u =>
      subst ht
      simp [godAlive] at hdead
  | step hstep _ ih =>
      exact ih (god_dead_preserved hstep hdead) ht

/-- Only `activeNihilism` transitions directly into `revaluation`. -/
theorem step_to_revaluation_must_be_active {s : CulturalState}
    (hstep : CulturalStep s .revaluation) :
    s = .activeNihilism := by
  cases hstep
  rfl

/-- **Necessity of active nihilism**: any path from a state distinct from
    `revaluation` to `revaluation` must pass through `activeNihilism`. -/
theorem revaluation_requires_active_nihilism {s : CulturalState}
    (hne : s ≠ .revaluation) (hreach : Reachable s .revaluation) :
    Reachable s .activeNihilism := by
  generalize ht : CulturalState.revaluation = target at hreach
  induction hreach with
  | refl u =>
      exact absurd ht.symm hne
  | step hstep hrest ih =>
      rename_i a b c
      by_cases hb : b = .revaluation
      · subst hb
        have ha : a = .activeNihilism := step_to_revaluation_must_be_active hstep
        subst ha
        exact Reachable.refl .activeNihilism
      · exact Reachable.step hstep (ih hb ht)

/-- Revaluation is reachable from `transcendentGrounded` (via the death of
    God and active nihilism). -/
theorem revaluation_reachable_from_transcendent :
    Reachable .transcendentGrounded .revaluation :=
  Reachable.step .deathOfGod
    (Reachable.step .hammerFromShadow
      (Reachable.step .createValues (Reachable.refl .revaluation)))

/-- Revaluation restores coherent grounding immanently, without reviving a
    transcendent God. -/
theorem revaluation_coherent_and_immanent :
    coherentGrounding .revaluation = true ∧
      godAlive .revaluation = false ∧
      immanentValues .revaluation = true :=
  ⟨rfl, rfl, rfl⟩

/-- Primary published works grounding this module. -/
def nihilismSources : List Work :=
  [gayScience, thusSpokeZarathustra, genealogyOfMorals, twilightOfIdols]

theorem nihilism_sources_in_corpus :
    allTrue (nihilismSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
