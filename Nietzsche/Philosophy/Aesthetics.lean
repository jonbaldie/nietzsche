import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Aesthetics and the Birth of Tragedy

  Formalises Nietzsche's early aesthetics of Attic tragedy
  (*The Birth of Tragedy* §§1–15, 24):

  1. **Apollonian–Dionysian synthesis (*BT* §1)**: Attic tragedy arises from
     the union of Apollonian form/individuation and Dionysian music/depth,
     uncorrupted by Socratic theoretical optimism.
  2. **The Socratic-Euripidean turn (*BT* §§12–15)**: imposing Socratic
     rationalist optimism ("virtue is knowledge; sin is ignorance; the
     virtuous man is happy") destroys the tragic synthesis.
  3. **Aesthetic justification through pleasure in dissonance (*BT* §§5, 24)**:
     *BT* §24 explains aesthetic justification through tragic myth's capacity
     to elicit *pleasure in musical dissonance* — requiring *both* Dionysian
     depth and Apollonian transfiguring form (hence presupposing Attic tragedy)
     *plus* `pleasureInDissonance`.  We prove that `justifiesViaDissonance`
     strictly implies `isAtticTragedy` (so no non-Dionysian culture can justify
     via dissonance), while remaining genuinely distinct from `isAtticTragedy`.
-/

/-- An artistic culture characterised by its drives, whether it achieves
    *BT* §24's pleasure in musical/tragic dissonance, and whether Socratic
    optimism dominates. -/
structure ArtisticCulture where
  apollonian : Bool
  dionysian : Bool
  pleasureInDissonance : Bool
  socraticOptimism : Bool
  deriving DecidableEq, Repr

/-- Attic tragedy (*BT* §§1, 12): requires both Apollonian form and Dionysian
    depth in tension without Socratic suppression. -/
def isAtticTragedy (c : ArtisticCulture) : Bool :=
  c.apollonian && c.dionysian && !c.socraticOptimism

/-- *BT* §24 aesthetic justification: requires Attic tragedy's Apollonian–
    Dionysian synthesis *and* the transfiguration of primordial suffering into
    pleasure in dissonance (`pleasureInDissonance`). -/
def justifiesViaDissonance (c : ArtisticCulture) : Bool :=
  isAtticTragedy c && c.pleasureInDissonance

/-- The Socratic-Euripidean turn (*BT* §§12–15): imposes Socratic theoretical
    optimism. -/
def applySocraticTurn (c : ArtisticCulture) : ArtisticCulture :=
  { c with socraticOptimism := true }

/-- Canonical Attic tragic culture achieving *BT* §24 aesthetic justification. -/
def atticTragicCulture : ArtisticCulture :=
  { apollonian := true
    dionysian := true
    pleasureInDissonance := true
    socraticOptimism := false }

/-- Pure Apollonian culture (without Dionysian depth) is not tragedy. -/
theorem apollonian_without_dionysian_not_tragic (c : ArtisticCulture)
    (hd : c.dionysian = false) :
    isAtticTragedy c = false := by
  unfold isAtticTragedy
  rw [hd]
  simp

/-- Pure Dionysian intoxication (without Apollonian form) is not tragedy. -/
theorem dionysian_without_apollonian_not_tragic (c : ArtisticCulture)
    (ha : c.apollonian = false) :
    isAtticTragedy c = false := by
  unfold isAtticTragedy
  rw [ha]
  simp

/-- Aesthetic justification via pleasure in dissonance (*BT* §24) strictly
    presupposes Attic tragedy — and in particular both Dionysian depth and
    Apollonian form. -/
theorem dissonance_justification_requires_tragedy (c : ArtisticCulture)
    (h : justifiesViaDissonance c = true) :
    isAtticTragedy c = true ∧ c.dionysian = true ∧ c.apollonian = true := by
  unfold justifiesViaDissonance isAtticTragedy at h
  unfold isAtticTragedy
  cases ha : c.apollonian <;> cases hd : c.dionysian <;>
    cases hp : c.pleasureInDissonance <;> cases hs : c.socraticOptimism <;>
    simp_all

/-- `justifiesViaDissonance` is strictly stronger than `isAtticTragedy`:
    there exist tragic drive-unions that have not articulated §24's pleasure
    in dissonance. -/
theorem dissonance_justification_strictly_stronger :
    ∃ c : ArtisticCulture,
      isAtticTragedy c = true ∧ justifiesViaDissonance c = false :=
  ⟨{ apollonian := true, dionysian := true, pleasureInDissonance := false,
     socraticOptimism := false }, rfl, rfl⟩

/-- Applying the Socratic turn destroys both Attic tragedy and aesthetic
    justification via pleasure in dissonance (*BT* §§12–15, 24). -/
theorem socratic_turn_destroys_tragedy_and_justification (c : ArtisticCulture) :
    isAtticTragedy (applySocraticTurn c) = false ∧
      justifiesViaDissonance (applySocraticTurn c) = false := by
  unfold applySocraticTurn justifiesViaDissonance isAtticTragedy
  simp

/-- Primary published work grounding this module. -/
def aestheticsSources : List Work :=
  [birthOfTragedy]

theorem aesthetics_sources_in_corpus :
    allTrue (aestheticsSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
