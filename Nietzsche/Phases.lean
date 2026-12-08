/-
  Phase theorems: the conventional three-period classification.

  With the cut-points adopted here (early 1872–1876, middle 1878–1882,
  mature 1883–1889), the principal books fall 2 / 2 / 5 across the phases
  and the full 1872–1889 corpus falls 3 / 4 / 5.  The classification is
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
    countPhase .early worksPublished1872to1889 = 3 := rfl

theorem works_1872to1889_middle_count :
    countPhase .middle worksPublished1872to1889 = 4 := rfl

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

/-- The early period begins with *Die Geburt der Tragödie* and the mature
    period ends outside the lifetime corpus with the post-collapse works,
    all composed in the mature period. -/
theorem post_collapse_all_mature :
    allTrue (postCollapseWorks.map fun w => decide (w.phase = .mature)) = true := rfl

end Nietzsche
