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
  2. **The Socratic-Euripidean turn (*BT* §§12–15)**: introducing Socratic
     rationalist optimism ("virtue is knowledge; sin is ignorance; the
     virtuous man is happy") expels the Dionysian from drama, destroying
     tragedy.
  3. **Aesthetic justification through pleasure in dissonance (*BT* §§5, 24)**:
     distinct from the structural definition of Attic tragedy, §24 explains
     aesthetic justification via tragic myth's capacity to confront primordial
     suffering/dissonance (`confrontsDissonance`) and transfigure it through
     Apollonian form (`transfiguresIntoPleasure`) — a mechanism precluded by
     Socratic optimism, which denies tragic dissonance.
-/

/-- An artistic culture characterised by its drives, its stance toward
    tragic dissonance (*BT* §24), and whether Socratic optimism dominates. -/
structure ArtisticCulture where
  apollonian : Bool
  dionysian : Bool
  confrontsDissonance : Bool
  socraticOptimism : Bool
  deriving DecidableEq, Repr

/-- Attic tragedy (*BT* §1, §12): requires both Apollonian form and Dionysian
    depth in tension without Socratic suppression. -/
def isAtticTragedy (c : ArtisticCulture) : Bool :=
  c.apollonian && c.dionysian && !c.socraticOptimism

/-- *BT* §24 aesthetic justification: transfiguring tragic dissonance into
    aesthetic pleasure requires confronting dissonance (which presupposes
    Dionysian depth) and giving it Apollonian form, without Socratic denial. -/
def justifiesViaDissonance (c : ArtisticCulture) : Bool :=
  c.confrontsDissonance && c.apollonian && !c.socraticOptimism

/-- The Socratic-Euripidean turn (*BT* §§12–15): imposes Socratic theoretical
    optimism (which treats suffering as remediable error rather than tragic
    dissonance). -/
def applySocraticTurn (c : ArtisticCulture) : ArtisticCulture :=
  { c with socraticOptimism := true }

/-- Canonical Attic tragic culture (Aeschylus / Sophocles). -/
def atticTragicCulture : ArtisticCulture :=
  { apollonian := true
    dionysian := true
    confrontsDissonance := true
    socraticOptimism := false }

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

/-- Applying the Socratic turn destroys both Attic tragedy and aesthetic
    justification via dissonance (*BT* §§12–15, 24). -/
theorem socratic_turn_destroys_tragedy_and_justification (c : ArtisticCulture) :
    isAtticTragedy (applySocraticTurn c) = false ∧
      justifiesViaDissonance (applySocraticTurn c) = false := by
  unfold applySocraticTurn isAtticTragedy justifiesViaDissonance
  simp

/-- Any Attic tragic culture that confronts Dionysian dissonance achieves
    *BT* §24's aesthetic justification. -/
theorem tragic_culture_justifies_via_dissonance (c : ArtisticCulture)
    (htrag : isAtticTragedy c = true)
    (hdiss : c.confrontsDissonance = true) :
    justifiesViaDissonance c = true := by
  unfold isAtticTragedy at htrag
  unfold justifiesViaDissonance
  cases ha : c.apollonian <;> cases hd : c.dionysian <;> cases hs : c.socraticOptimism <;>
    simp_all

/-- `isAtticTragedy` and `justifiesViaDissonance` are genuinely distinct
    predicates: confronting dissonance with Apollonian form does not by itself
    guarantee Dionysian music/tragedy. -/
theorem tragedy_and_dissonance_justification_distinct :
    ∃ c : ArtisticCulture,
      justifiesViaDissonance c = true ∧ isAtticTragedy c = false :=
  ⟨{ apollonian := true, dionysian := false, confrontsDissonance := true,
     socraticOptimism := false }, rfl, rfl⟩

/-- Primary published work grounding this module. -/
def aestheticsSources : List Work :=
  [birthOfTragedy]

theorem aesthetics_sources_in_corpus :
    allTrue (aestheticsSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
