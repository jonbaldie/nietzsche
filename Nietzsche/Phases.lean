/-
  Phase theorems: the conventional three-period classification.

  With the cut-points adopted here (early 1872–1876, middle 1878–1882,
  mature 1883–1889), the principal books fall 2 / 2 / 5 across the phases
  and the full 1872–1889 corpus falls 2 / 6 / 5.  The classification is
  total (every work has exactly one phase) and period-ordered: each
  phase's first-publication years precede the next phase's.
-/

import Nietzsche.Corpus

namespace Nietzsche

theorem principal_early_count : countPhase .early principalWorks = 2 := rfl

theorem principal_middle_count : countPhase .middle principalWorks = 2 := rfl

theorem principal_mature_count : countPhase .mature principalWorks = 5 := rfl

theorem principal_phases_partition :
    countPhase .early principalWorks
      + countPhase .middle principalWorks
      + countPhase .mature principalWorks
    = principalWorks.length := rfl

theorem works_1872to1889_early_count :
    countPhase .early worksPublished1872to1889 = 2 := rfl

theorem works_1872to1889_middle_count :
    countPhase .middle worksPublished1872to1889 = 6 := rfl

theorem works_1872to1889_mature_count :
    countPhase .mature worksPublished1872to1889 = 5 := rfl

theorem works_1872to1889_phases_partition :
    countPhase .early worksPublished1872to1889
      + countPhase .middle worksPublished1872to1889
      + countPhase .mature worksPublished1872to1889
    = worksPublished1872to1889.length := rfl

/-- Every phase is non-empty in the principal corpus. -/
theorem phases_nonempty :
    countPhase .early principalWorks > 0 ∧
      countPhase .middle principalWorks > 0 ∧
      countPhase .mature principalWorks > 0 := by decide

/-- Boundary between early and middle: the last early composition ends
    before the first middle work is published. -/
theorem early_before_middle :
    untimelyMeditations.composedEnd < humanAllTooHuman.firstPublished := by decide

/-- Boundary between middle and mature: *Die fröhliche Wissenschaft* is
    published before *Also sprach Zarathustra* begins. -/
theorem middle_before_mature :
    gayScience.firstPublished < thusSpokeZarathustra.firstPublished := by decide

/-- The early period begins with *Die Geburt der Tragödie*.  The three
    1888 post-collapse books are mature; the 1873 essay *Über Wahrheit
    und Lüge*, published in 1896, remains an early-period work. -/
theorem post_collapse_1888_works_mature :
    allTrue ([antichrist, nietzscheContraWagner, ecceHomo].map
      fun w => decide (w.phase = .mature)) = true := rfl

theorem truth_and_lies_is_early : truthAndLies.phase = .early := rfl

end Nietzsche
