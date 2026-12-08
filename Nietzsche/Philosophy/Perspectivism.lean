import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Perspectivism, Affective Objectivity, and the "True World"

  Formalises two central epistemological theses in Nietzsche's mature works:

  1. **Perspectival objectivity** (*On the Genealogy of Morals* III §12;
     *Beyond Good and Evil* §§2, 34): there is no unperspectival "view from
     nowhere"; objectivity is not disinterested contemplation without affects,
     but the capacity to bring *more* distinct perspectives/affects to bear on
     an object.  We prove monotonicity, union-additivity, strict enrichment
     under novel perspectives, and the incompleteness of any single perspective
     when perspectives are genuinely complementary.
  2. **Collapse of the Two-World Metaphysics** (*Twilight of the Idols*,
     "How the 'True World' Finally Became a Fable"): once the transcendent
     "true world" is abolished as useless and superfluous, the "apparent world"
     — defined strictly by its privative contrast to the true world — is
     abolished along with it.
-/

/-- A perspectival system over a domain `D`, a type of perspectives/affects `P`,
    and a type of observable features `F`.  `sees p x f` means feature `f` of
    object `x` is disclosed from perspective `p`. -/
structure PerspectivalSystem (D P F : Type) where
  sees : P → D → F → Prop

/-- A set of perspectives `S` (represented as a predicate `P → Prop`) discloses
    feature `f` of `x` iff at least one perspective in `S` discloses `f`.
    This models *GM* III §12's multi-perspectival "objectivity". -/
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
    allowing more affects/perspectives to speak about `x` can never lose
    disclosed features — objectivity is monotone in the set of eyes. -/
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

/-- **Strict enrichment**: if a new perspective `q` sees a feature `f` that no
    perspective in `S` sees, then adjoining `q` to `S` strictly expands
    objectivity at `x`. -/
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
    single perspective `p` has a blind spot — some feature `f` visible from
    another perspective `q` that `p` itself does not see. -/
def HasBlindSpots {D P F : Type} (sys : PerspectivalSystem D P F) (x : D) : Prop :=
  ∀ p : P, ∃ q : P, ∃ f : F, sys.sees q x f ∧ ¬ sys.sees p x f

/-- **No single perspective is complete**: under genuine complementarity, no
    single perspective `p` equals the full multi-perspectival objectivity over
    all perspectives. -/
theorem no_single_perspective_complete {D P F : Type} (sys : PerspectivalSystem D P F)
    (x : D) (hcomp : HasBlindSpots sys x) (p : P) :
    ¬ (∀ f, Objectivity sys (fun _ => True) x f → sys.sees p x f) := by
  intro hall
  obtain ⟨q, f, hqsees, hnotp⟩ := hcomp p
  have hobj : Objectivity sys (fun _ => True) x f := ⟨q, trivial, hqsees⟩
  exact hnotp (hall f hobj)

/-! ### "How the 'True World' Finally Became a Fable" (*TI*) -/

/-- The six stages of the history of the "true world" in *Götzendämmerung*. -/
inductive FableStage where
  | platonism       -- 1. True world attainable for the wise, pious, virtuous
  | christianity    -- 2. Unattainable for now, promised to the sinner who repents
  | kantianism      -- 3. Unattainable, indemonstrable, unpromisable, yet an imperative
  | positivism      -- 4. Unattainable → unknown → neither consoling nor obligating
  | freeSpirit      -- 5. An idea grown useless and superfluous → abolished
  | noonOfHumanity  -- 6. With the true world we have also abolished the apparent one!
  deriving DecidableEq, Repr

/-- Whether the stage posits a transcendent "true world" behind appearances. -/
def positsTrueWorld : FableStage → Bool
  | .platonism      => true
  | .christianity   => true
  | .kantianism     => true
  | .positivism     => true
  | .freeSpirit     => false
  | .noonOfHumanity => false

/-- A two-world metaphysics defines "merely apparent" strictly in contrast to
    a posited transcendent true world. -/
def hasMerelyApparentWorld (s : FableStage) : Prop :=
  positsTrueWorld s = true

/-- **Stage 6 theorem (*TI* "How the 'True World' Finally Became a Fable" §6)**:
    once the transcendent true world is abolished (`positsTrueWorld s = false`),
    the category of a "merely apparent world" collapses with it. -/
theorem abolishing_true_world_abolishes_apparent (s : FableStage)
    (habolished : positsTrueWorld s = false) :
    ¬ hasMerelyApparentWorld s := by
  unfold hasMerelyApparentWorld
  rw [habolished]
  decide

theorem noon_has_neither_true_nor_apparent :
    positsTrueWorld .noonOfHumanity = false ∧ ¬ hasMerelyApparentWorld .noonOfHumanity := by
  exact ⟨rfl, abolishing_true_world_abolishes_apparent .noonOfHumanity rfl⟩

/-- Primary published works grounding this module. -/
def perspectivismSources : List Work :=
  [beyondGoodAndEvil, genealogyOfMorals, twilightOfIdols]

theorem perspectivism_sources_in_corpus :
    allTrue (perspectivismSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
