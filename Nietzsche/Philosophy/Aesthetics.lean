import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Aesthetics and the Birth of Tragedy

  Formalises Nietzsche's early aesthetics of Attic tragedy
  (*The Birth of Tragedy* §§1–15, 24):

  1. **Apollonian–Dionysian synthesis**: Attic tragedy arises only from the
     creative tension of *both* the Apollonian drive (individuation, form,
     measure, dream) and the Dionysian drive (dissolution of individuation,
     intoxication, music) — uncorrupted by Socratic theoretical optimism.
  2. **The Socratic turn** (*BT* §§12–15): Socratic rationalism ("virtue is
     knowledge; sin is ignorance; the virtuous man is happy") expels the
     Dionysian from drama, destroying the tragic synthesis.
  3. **Aesthetic justification** (*BT* §§5, 24): existence and the world are
     justified only as an aesthetic phenomenon, realised in the tragic union
     rather than in moral or dialectical optimism.
-/

/-- An artistic culture characterised by the presence of the Apollonian drive,
    the Dionysian drive, and Socratic theoretical optimism. -/
structure ArtisticCulture where
  apollonian : Bool
  dionysian : Bool
  socraticOptimism : Bool
  deriving DecidableEq, Repr

/-- Attic tragedy requires both Apollonian form and Dionysian depth without
    Socratic suppression of the Dionysian (*BT* §§1, 12). -/
def isAtticTragedy (c : ArtisticCulture) : Bool :=
  c.apollonian && c.dionysian && !c.socraticOptimism

/-- Aesthetic justification of existence in *The Birth of Tragedy* (§§5, 24)
    is realised in the tragic synthesis. -/
def aestheticallyJustified (c : ArtisticCulture) : Bool :=
  isAtticTragedy c

/-- The Socratic-Euripidean turn (*BT* §§12–15): introduces theoretical
    optimism and expels the Dionysian element. -/
def applySocraticTurn (c : ArtisticCulture) : ArtisticCulture :=
  { c with dionysian := false, socraticOptimism := true }

/-- Canonical Attic tragic culture (Aeschylus / Sophocles). -/
def atticTragicCulture : ArtisticCulture :=
  { apollonian := true, dionysian := true, socraticOptimism := false }

/-- Pure Apollonian culture (plastic/epic dream without Dionysian depth) is
    not tragedy. -/
theorem apollonian_without_dionysian_not_tragic (c : ArtisticCulture)
    (hd : c.dionysian = false) :
    isAtticTragedy c = false := by
  unfold isAtticTragedy
  rw [hd]
  simp

/-- Pure Dionysian intoxication without Apollonian form is not tragedy. -/
theorem dionysian_without_apollonian_not_tragic (c : ArtisticCulture)
    (ha : c.apollonian = false) :
    isAtticTragedy c = false := by
  unfold isAtticTragedy
  rw [ha]
  simp

/-- Any culture dominated by Socratic theoretical optimism fails to sustain
    Attic tragedy (*BT* §§12–15). -/
theorem socratic_optimism_precludes_tragedy (c : ArtisticCulture)
    (hs : c.socraticOptimism = true) :
    isAtticTragedy c = false := by
  unfold isAtticTragedy
  rw [hs]
  simp

/-- Applying the Socratic turn destroys tragedy for *every* culture `c`. -/
theorem socratic_turn_destroys_tragedy (c : ArtisticCulture) :
    isAtticTragedy (applySocraticTurn c) = false := by
  unfold applySocraticTurn isAtticTragedy
  simp

/-- Attic tragedy achieves the aesthetic justification of existence (*BT* §§5, 24). -/
theorem attic_tragedy_is_justified :
    isAtticTragedy atticTragicCulture = true ∧
      aestheticallyJustified atticTragicCulture = true :=
  ⟨rfl, rfl⟩

/-- Primary published work grounding this module. -/
def aestheticsSources : List Work :=
  [birthOfTragedy]

theorem aesthetics_sources_in_corpus :
    allTrue (aestheticsSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
