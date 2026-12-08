import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Perspectivism, Affective Objectivity, and the "True World"

  Formalises two central epistemological themes in Nietzsche's mature works:

  1. **Perspectival objectivity** (*On the Genealogy of Morals* III §12;
     *Beyond Good and Evil* §§2, 34): objectivity is not disinterested
     contemplation without affects, but the capacity to bring *more* distinct
     perspectives/affects to bear on an object.  We prove monotonicity,
     union-additivity, strict enrichment under novel perspectives,
     `no_view_from_nowhere`, and `no_single_perspective_complete` under
     genuine complementarity (`HasBlindSpots`).
  2. **History of an Error** (*Twilight of the Idols*, "How the 'True World'
     Finally Became a Fable", stages 1–6): models all six stages with distinct
     epistemic/normative profiles — explicitly encoding `known : Bool` for
     Stage 4 ("unattained → unknown → non-obligating") and proving a *general*
     relational-contrast theorem over arbitrary `FableProfile`s plus the
     coherence-enforcing transition from Stage 5 (`freeSpirit`) to Stage 6
     (`noonOfHumanity`).
-/

/-- A perspectival system over a domain `D`, a type of perspectives/affects `P`,
    and a type of observable features `F`.  `sees p x f` means feature `f` of
    object `x` is disclosed from perspective `p`. -/
structure PerspectivalSystem (D P F : Type) where
  sees : P → D → F → Prop

/-- A set of perspectives `S` (predicate `P → Prop`) discloses feature `f` of
    `x` iff at least one perspective in `S` discloses `f`. -/
def Objectivity {D P F : Type} (sys : PerspectivalSystem D P F)
    (S : P → Prop) (x : D) (f : F) : Prop :=
  ∃ p, S p ∧ sys.sees p x f

/-- Subset inclusion of perspective sets. -/
def PerspSubset {P : Type} (S T : P → Prop) : Prop :=
  ∀ p, S p → T p

/-- Union of two perspective sets. -/
def PerspUnion {P : Type} (S T : P → Prop) : P → Prop :=
  fun p => S p ∨ T p

/-- **Monotonicity of perspectival objectivity (*GM* III §12)**:
    allowing more perspectives to speak about `x` never loses disclosed
    features. -/
theorem objectivity_monotone {D P F : Type} (sys : PerspectivalSystem D P F)
    {S T : P → Prop} (hsub : PerspSubset S T) (x : D) (f : F) :
    Objectivity sys S x f → Objectivity sys T x f := by
  rintro ⟨p, hpS, hsees⟩
  exact ⟨p, hsub p hpS, hsees⟩

/-- **Union law**: combining two sets of perspectives discloses exactly the
    union of what each set discloses. -/
theorem objectivity_union {D P F : Type} (sys : PerspectivalSystem D P F)
    (S T : P → Prop) (x : D) (f : F) :
    Objectivity sys (PerspUnion S T) x f ↔
      Objectivity sys S x f ∨ Objectivity sys T x f := by
  constructor
  · rintro ⟨p, hpS | hpT, hsees⟩
    · exact Or.inl ⟨p, hpS, hsees⟩
    · exact Or.inr ⟨p, hpT, hsees⟩
  · rintro (⟨p, hpS, hsees⟩ | ⟨p, hpT, hsees⟩)
    · exact ⟨p, Or.inl hpS, hsees⟩
    · exact ⟨p, Or.inr hpT, hsees⟩

/-- **Strict enrichment**: adjoining a perspective `q` that discloses a feature
    `f` unseen by `S` strictly expands objectivity at `x`. -/
theorem objectivity_strictly_enriched {D P F : Type} (sys : PerspectivalSystem D P F)
    (S : P → Prop) (q : P) (x : D) (f : F)
    (hnew : sys.sees q x f)
    (hunseen : ¬ Objectivity sys S x f) :
    Objectivity sys (fun p => S p ∨ p = q) x f ∧ ¬ Objectivity sys S x f := by
  exact ⟨⟨q, Or.inr rfl, hnew⟩, hunseen⟩

/-- The empty set of perspectives ("disinterested contemplation without any
    affect or standpoint") discloses nothing (*GM* III §12). -/
theorem no_view_from_nowhere {D P F : Type} (sys : PerspectivalSystem D P F)
    (x : D) (f : F) :
    ¬ Objectivity sys (fun _ => False) x f := by
  rintro ⟨_, hfalse, _⟩
  exact hfalse

/-- A perspectival system has **genuine complementarity** at `x` when every
    single perspective `p` has a blind spot seen by another perspective `q`. -/
def HasBlindSpots {D P F : Type} (sys : PerspectivalSystem D P F) (x : D) : Prop :=
  ∀ p : P, ∃ q : P, ∃ f : F, sys.sees q x f ∧ ¬ sys.sees p x f

/-- **No single perspective is complete** under genuine complementarity. -/
theorem no_single_perspective_complete {D P F : Type} (sys : PerspectivalSystem D P F)
    (x : D) (hcomp : HasBlindSpots sys x) (p : P) :
    ¬ (∀ f, Objectivity sys (fun _ => True) x f → sys.sees p x f) := by
  intro hall
  obtain ⟨q, f, hqsees, hnotp⟩ := hcomp p
  have hobj : Objectivity sys (fun _ => True) x f := ⟨q, trivial, hqsees⟩
  exact hnotp (hall f hobj)

/-! ### "How the 'True World' Finally Became a Fable" (*TI*, stages 1–6) -/

/-- The six stages of the history of the "true world" in *Götzendämmerung*. -/
inductive FableStage where
  | platonism       -- 1. Attainable for the wise, pious, virtuous
  | christianity    -- 2. Unattainable for now, promised to the repentant sinner
  | kantianism      -- 3. Unattainable, indemonstrable, unpromisable, yet an imperative
  | positivism      -- 4. Unattainable? At any rate unattained → unknown → non-obligating
  | freeSpirit      -- 5. An idea grown useless and superfluous → abolished
  | noonOfHumanity  -- 6. With the true world we have also abolished the apparent one!
  deriving DecidableEq, Repr

/-- Epistemic and normative profile of a stage in the *TI* fable. -/
structure FableProfile where
  attainedNow : Bool             -- attainable/inhabited in the present (stage 1)
  promised : Bool                -- promised for the future (stage 2)
  known : Bool                   -- epistemically known (true in stage 1; false once unattained in stage 4)
  obligating : Bool              -- still consoles or obligates (stages 1–3)
  trueWorldConcept : Bool        -- "true world" still posited as a concept (stages 1–4)
  apparentWorldContrast : Bool   -- "apparent world" still spoken of as a pole (stages 1–5)
  deriving DecidableEq, Repr

/-- Structural profile of each of the six *TI* stages. -/
def stageProfile : FableStage → FableProfile
  | .platonism      => ⟨true,  false, true,  true,  true,  true⟩
  | .christianity   => ⟨false, true,  true,  true,  true,  true⟩
  | .kantianism     => ⟨false, false, false, true,  true,  true⟩
  | .positivism     => ⟨false, false, false, false, true,  true⟩  -- unattained → unknown → non-obligating
  | .freeSpirit     => ⟨false, false, false, false, false, true⟩  -- true world abolished; step 6 not yet drawn
  | .noonOfHumanity => ⟨false, false, false, false, false, false⟩ -- apparent world abolished with the true one

/-- **All six stages of the *TI* fable have distinct structural profiles**. -/
theorem fable_stages_distinct (s₁ s₂ : FableStage)
    (h : stageProfile s₁ = stageProfile s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> first | rfl | cases h

/-- **Stage 4 epistemic-normative inference (*TI* "History of an Error" §4)**:
    positivism records the true world as unattained, hence unknown, hence
    neither consoling nor obligating, while still retaining the concept. -/
theorem positivism_unattained_unknown_nonobligating :
    let p := stageProfile .positivism
    p.attainedNow = false ∧ p.known = false ∧ p.obligating = false ∧
      p.trueWorldConcept = true := by
  decide

/-- Relational coherence of the two-world contrast: speaking of a "merely
    apparent world" presupposes a posited "true world" against which it is
    contrasted. -/
def TwoWorldCoherent (p : FableProfile) : Prop :=
  p.apparentWorldContrast = true → p.trueWorldConcept = true

/-- **General relational-contrast theorem (quantified over all profiles)**:
    for *any* `FableProfile` obeying `TwoWorldCoherent`, abolishing the true
    world (`trueWorldConcept = false`) forces `apparentWorldContrast = false`. -/
theorem abolishing_true_world_eliminates_apparent (p : FableProfile)
    (hcoh : TwoWorldCoherent p) (habolished : p.trueWorldConcept = false) :
    p.apparentWorldContrast = false := by
  cases happ : p.apparentWorldContrast with
  | false => rfl
  | true =>
      have htrue := hcoh happ
      rw [habolished] at htrue
      contradiction

/-- Operator enforcing relational two-world coherence: when the true world is
    abolished, the apparent-world contrast is dropped with it. -/
def enforceTwoWorldCoherence (p : FableProfile) : FableProfile :=
  if p.trueWorldConcept then p else { p with apparentWorldContrast := false }

/-- `enforceTwoWorldCoherence` restores `TwoWorldCoherent` for *every* profile. -/
theorem enforceTwoWorldCoherence_is_coherent (p : FableProfile) :
    TwoWorldCoherent (enforceTwoWorldCoherence p) := by
  unfold TwoWorldCoherent enforceTwoWorldCoherence
  cases h : p.trueWorldConcept <;> simp [h]

/-- **Stage 5 → Stage 6 transition (*TI* §§5–6)**: Stage 5 (`freeSpirit`)
    violates `TwoWorldCoherent`, and enforcing two-world coherence carries
    Stage 5 directly into Stage 6 (`noonOfHumanity`). -/
theorem stage5_coherence_transition_yields_stage6 :
    ¬ TwoWorldCoherent (stageProfile .freeSpirit) ∧
      enforceTwoWorldCoherence (stageProfile .freeSpirit) = stageProfile .noonOfHumanity := by
  refine ⟨?_, rfl⟩
  intro hcoh
  have h := hcoh rfl
  contradiction

/-- Primary published works grounding this module. -/
def perspectivismSources : List Work :=
  [beyondGoodAndEvil, genealogyOfMorals, twilightOfIdols]

theorem perspectivism_sources_in_corpus :
    allTrue (perspectivismSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
