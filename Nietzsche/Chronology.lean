/-
  Chronology theorems: ordering, distinctness, spans and gaps.

  Two gap notions are distinguished:
  * first-publication gaps (successive `firstPublished` years), and
  * activity gaps (a work's start minus the previous work's `composedEnd`),
    which account for multi-year composition spans such as the four
    *Unzeitgemäße Betrachtungen* meditations (1873–1876).
-/

import Nietzsche.Corpus

namespace Nietzsche

/-- True iff every adjacent pair is strictly increasing. -/
def strictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyIncreasing (b :: rest)

/-- True iff every adjacent pair is non-decreasing. -/
def sortedLE : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && sortedLE (b :: rest)

/-- Differences between successive elements. -/
def successiveGaps : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: successiveGaps (b :: rest)

/-- Gaps between a work's first publication and the previous work's
    composition end.  Truncated subtraction: a work appearing inside the
    previous work's composition span contributes gap 0. -/
def activityGaps : List Work → List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => (b.firstPublished - a.composedEnd) :: activityGaps (b :: rest)

theorem principal_count : principalWorks.length = 9 := rfl

theorem supplements_count : supplements.length = 3 := rfl

theorem other_lifetime_count : otherLifetimeWorks.length = 2 := rfl

theorem works_1872to1889_count : worksPublished1872to1889.length = 14 := rfl

theorem post_collapse_count : postCollapseWorks.length = 4 := rfl

theorem all_published_count : allPublishedWorks.length = 18 := rfl

theorem principal_years_ordered :
    strictlyIncreasing (pubYears principalWorks) = true := rfl

/-- Non-decreasing: two first-publication years are shared
    (1872: *Geburt* and the Basel lectures; 1882: *Gay Science* and the
    Messina idylls). -/
theorem works_1872to1889_years_ordered :
    sortedLE (pubYears worksPublished1872to1889) = true := rfl

/-- The full corpus is non-decreasing in publication year; *Der Antichrist* and
    *Nietzsche contra Wagner* were both published in 1895. -/
theorem all_published_years_ordered :
    sortedLE (pubYears allPublishedWorks) = true := rfl

theorem german_titles_distinct :
    distinctString (allPublishedWorks.map Work.germanTitle) = true := rfl

theorem english_titles_distinct :
    distinctString (allPublishedWorks.map Work.englishTitle) = true := rfl

/-- The principal books span 1872 to 1889 (seventeen calendar years). -/
theorem principal_first : firstOf principalWorks = some birthOfTragedy := rfl

theorem principal_last : lastOf principalWorks = some twilightOfIdols := rfl

theorem principal_span_years :
    twilightOfIdols.firstPublished - birthOfTragedy.firstPublished = 17 := rfl

/--
  First-publication gaps of the principal books: 1, 5, 4, 1, 3, 1, 1, 1.
  The largest is the five years from the first *Unzeitgemäße Betrachtung*
  (1873) to *Menschliches, Allzumenschliches* (1878); the meditations
  themselves continued to 1876, so the activity gap is smaller (below).
-/
theorem principal_first_publication_gaps :
    successiveGaps (pubYears principalWorks) = [1, 5, 4, 1, 3, 1, 1, 1] := rfl

theorem principal_max_first_publication_gap :
    maxOf (successiveGaps (pubYears principalWorks)) = 5 := rfl

/--
  Including the supplements, first publications run 1872, 1873, 1878, 1879,
  1880, 1881, 1882, 1883, 1886, 1887, 1888, 1889.  The largest gap remains
  the five years from the first *Unzeitgemäße Betrachtung* (1873) to
  *Menschliches* (1878); accounting for the meditations' composition span
  (next theorem) closes it to a two-year maximum successive gap at year
  granularity (see `activityGaps`).
-/
theorem works_1872to1889_max_first_publication_gap :
    maxOf (successiveGaps (pubYears worksPublished1872to1889)) = 5 := rfl

/--
  Activity gaps of the principal books: 2, 2, 4, 1, 1, 1, 1, 1.
  The four-year interval is 1878 (*Menschliches*) to 1882 (*Die fröhliche
  Wissenschaft*); it contains the two supplements *Der Wanderer und sein
  Schatten* (1880) and *Morgenröthe* (1881).
-/
theorem principal_activity_gaps :
    activityGaps principalWorks = [2, 2, 4, 1, 1, 1, 1, 1] := rfl

theorem principal_max_activity_gap :
    maxOf (activityGaps principalWorks) = 4 := rfl

/-- With supplements included, no activity gap exceeds two years:
    the 1879–1882 publications fill that interval. -/
theorem works_1872to1889_max_activity_gap :
    maxOf (activityGaps worksPublished1872to1889) = 2 := rfl

/-- *Zarathustra* was composed over three years (1883–1885) with all four
    parts published as they were completed. -/
theorem zarathustra_composition_span :
    thusSpokeZarathustra.composedEnd - thusSpokeZarathustra.firstPublished = 2 := rfl

theorem untimely_composition_span :
    untimelyMeditations.composedEnd - untimelyMeditations.firstPublished = 3 := rfl

end Nietzsche
