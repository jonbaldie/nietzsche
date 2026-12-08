/-
  Structure theorems: internal division of the major works.

  Part lists (`untimelyParts`, `zarathustraParts`, `genealogyTreatises`)
  are data; their lengths pin the familiar counts.  Aphorism and section
  counts are standard numbers for the commonly cited editions
  (README §8): *Die Geburt der Tragödie* has 25 sections; *Menschliches,
  Allzumenschliches* has 638 aphorisms; *Die fröhliche Wissenschaft*
  (1887 second edition) has 5 books and 383 aphorisms; *Jenseits von Gut
  und Böse* has 9 parts and 296 aphorisms.  Theorems below pin these
  numbers and their sum; they certify internal arithmetic of the encoded
  data, not the (edition-dependent) scholarship itself.
-/

import Nietzsche.Corpus

namespace Nietzsche

theorem untimely_parts_count : untimelyParts.length = 4 := rfl

theorem zarathustra_parts_count : zarathustraParts.length = 4 := rfl

theorem genealogy_treatises_count : genealogyTreatises.length = 3 := rfl

/-- The *Unzeitgemäßen Betrachtungen* run 1873 to 1876. -/
theorem untimely_parts_years :
    (untimelyParts.map SubWork.year) = [1873, 1874, 1874, 1876] := rfl

theorem zarathustra_parts_years :
    (zarathustraParts.map SubWork.year) = [1883, 1883, 1884, 1885] := rfl

theorem genealogy_treatises_years :
    (genealogyTreatises.map SubWork.year) = [1887, 1887, 1887] := rfl

/-- *Die Geburt der Tragödie* has 25 sections. -/
def birthSections : Nat := 25

theorem birth_sections_count : birthSections = 25 := rfl

/-- *Menschliches, Allzumenschliches* has 638 aphorisms. -/
def humanAphorisms : Nat := 638

/-- *Die fröhliche Wissenschaft*, second edition (1887): 5 books,
    383 aphorisms (the fifth book was added in 1887). -/
def gayScienceBooks : Nat := 5

def gayScienceAphorisms : Nat := 383

/-- *Jenseits von Gut und Böse*: 9 parts, 296 aphorisms. -/
def beyondParts : Nat := 9

def beyondAphorisms : Nat := 296

/-- Total aphorisms of the three aphoristic middle/mature books: 1317. -/
def aphoristicTotal : Nat := humanAphorisms + gayScienceAphorisms + beyondAphorisms

theorem aphoristic_total : aphoristicTotal = 1317 := rfl

theorem beyond_parts_exceed_gay_books : beyondParts > gayScienceBooks := by decide

end Nietzsche
