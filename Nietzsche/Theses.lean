/-
  Thesis theorems: first prominent public appearances of the thirteen
  formalised theses in the published output.

  `worksWith t` lists every corpus work whose `theses` field contains `t`,
  in publication order; `firstWith t` is the head of that list — the first
  work with a prominent statement of the thesis.  Attributions are
  interpretive and non-exhaustive (README §6): precursor remarks may exist
  in earlier works, and works assigned `theses := []` (poetry, applied
  polemic, cultural criticism) make no claim that nothing thesis-like is
  said there.
-/

import Nietzsche.Corpus

namespace Nietzsche

/-- All works in the corpus prominently stating thesis `t`, in publication order. -/
def worksWith (t : Thesis) : List Work :=
  allPublishedWorks.filter fun w => decide (t ∈ w.theses)

/-- First prominent appearance of thesis `t`, if any. -/
def firstWith (t : Thesis) : Option Work :=
  firstOf (worksWith t)

/-- First-publication year of thesis `t`'s first prominent appearance. -/
def firstWithYear (t : Thesis) : Nat :=
  match firstWith t with
  | some w => w.firstPublished
  | none => 0

/-- Every thesis in the alphabet is attested somewhere in the corpus. -/
def allTheses : List Thesis :=
  [.apollonianDionysian, .godIsDead, .eternalRecurrence, .amorFati, .overman,
    .willToPower, .masterSlaveMorality, .ressentiment,
    .christianMoralityCritique, .herdMorality, .perspectivism, .freeSpirit,
    .nihilism]

theorem every_thesis_attested :
    allTrue (allTheses.map fun t => decide (worksWith t ≠ [])) = true := rfl

theorem first_apollonian_dionysian :
    firstWith .apollonianDionysian = some birthOfTragedy := rfl

theorem first_free_spirit : firstWith .freeSpirit = some humanAllTooHuman := rfl

theorem first_god_is_dead : firstWith .godIsDead = some gayScience := rfl

theorem first_eternal_recurrence :
    firstWith .eternalRecurrence = some gayScience := rfl

theorem first_amor_fati : firstWith .amorFati = some gayScience := rfl

theorem first_overman : firstWith .overman = some thusSpokeZarathustra := rfl

theorem first_will_to_power :
    firstWith .willToPower = some thusSpokeZarathustra := rfl

theorem first_master_slave_morality :
    firstWith .masterSlaveMorality = some beyondGoodAndEvil := rfl

theorem first_ressentiment : firstWith .ressentiment = some beyondGoodAndEvil := rfl

theorem first_perspectivism : firstWith .perspectivism = some beyondGoodAndEvil := rfl

theorem first_herd_morality : firstWith .herdMorality = some beyondGoodAndEvil := rfl

theorem first_christian_morality_critique :
    firstWith .christianMoralityCritique = some thusSpokeZarathustra := rfl

theorem first_nihilism : firstWith .nihilism = some genealogyOfMorals := rfl

/-- "God is dead" precedes the Übermensch: 1882 < 1883. -/
theorem god_is_dead_before_overman :
    firstWithYear .godIsDead < firstWithYear .overman := by decide

/-- The Übermensch precedes master–slave morality: 1883 < 1886. -/
theorem overman_before_master_slave :
    firstWithYear .overman < firstWithYear .masterSlaveMorality := by decide

/-- Master–slave morality precedes systematic nihilism-critique: 1886 < 1887. -/
theorem master_slave_before_nihilism :
    firstWithYear .masterSlaveMorality < firstWithYear .nihilism := by decide

/-- *Die fröhliche Wissenschaft* is the single debut of three theses. -/
theorem gay_science_debuts :
    firstWithYear .godIsDead = 1882 ∧
      firstWithYear .eternalRecurrence = 1882 ∧
      firstWithYear .amorFati = 1882 := by decide

/-- "God is dead" is prominent in exactly two corpus works:
    *Die fröhliche Wissenschaft* (1882) and *Ecce Homo* (written 1888). -/
theorem god_is_dead_works_count : (worksWith .godIsDead).length = 2 := rfl

/-- The will to power is prominent in exactly three works:
    *Zarathustra*, *Beyond Good and Evil* and *Twilight of the Idols*. -/
theorem will_to_power_works_count : (worksWith .willToPower).length = 3 := rfl

/-- The free-spirit stance is prominent in exactly five works:
    *Menschliches*, *Vermischte Meinungen und Sprüche*, *Der Wanderer und
    sein Schatten*, *Morgenröthe* and *Beyond Good and Evil*. -/
theorem free_spirit_works_count : (worksWith .freeSpirit).length = 5 := rfl

/-- Nihilism is prominent in exactly two works: *Genealogy* and *Antichrist*. -/
theorem nihilism_works_count : (worksWith .nihilism).length = 2 := rfl

end Nietzsche
