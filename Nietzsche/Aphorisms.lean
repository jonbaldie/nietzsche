/-
  Famous passages: six canonical quotations with work, section, German
  original and English translation.

  Wording follows the commonly quoted forms; punctuation and section
  numbering vary slightly by edition, and the eternal-recurrence passage
  is abridged (marked with `[…]`).  Translations are the author's own,
  close to the standard English renderings.
-/

import Nietzsche.Corpus

namespace Nietzsche

/-- Six canonical passages from the published output. -/
def famousPassages : List Aphorism :=
  [{ workGermanTitle := "Die fröhliche Wissenschaft"
     sectionRef := "§125"
     german := "Gott ist tot. Gott bleibt tot. Und wir haben ihn getötet."
     english := "God is dead. God remains dead. And we have killed him." },
   { workGermanTitle := "Die fröhliche Wissenschaft"
     sectionRef := "§341"
     german := "Wie, wenn dir eines Tages oder einer Nacht ein Dämon in deine einsamste Einsamkeit nachfolgte und dir sagte: Dieses Leben, wie du es jetzt lebst und gelebt hast, musst du noch einmal und noch unzählige Male leben […]"
     english := "What if some day or night a demon were to steal after you into your loneliest loneliness and say to you: This life as you now live it and have lived it, you will have to live once more and innumerable times more […]" },
   { workGermanTitle := "Jenseits von Gut und Böse"
     sectionRef := "§146"
     german := "Wer mit Ungeheuern kämpft, mag zusehn, dass er nicht dabei zum Ungeheuer wird."
     english := "He who fights with monsters should be careful lest he thereby become a monster." },
   { workGermanTitle := "Götzendämmerung, oder, Wie man mit dem Hammer philosophiert"
     sectionRef := "Sprüche und Pfeile, §8"
     german := "Was mich nicht umbringt, macht mich stärker."
     english := "What does not kill me makes me stronger." },
   { workGermanTitle := "Götzendämmerung, oder, Wie man mit dem Hammer philosophiert"
     sectionRef := "Sprüche und Pfeile, §12"
     german := "Hat man sein Warum, des Lebens, so verträgt man sich fast mit jedem Wie?"
     english := "If one has one's why — of life — one can reconcile oneself with almost every how." },
   { workGermanTitle := "Ecce Homo, wie man wird, was man ist"
     sectionRef := "Warum ich ein Schicksal bin, §1"
     german := "Ich bin kein Mensch, ich bin Dynamit."
     english := "I am not a man, I am dynamite." }]

/-- German originals of the passages are non-empty. -/
def passagesGermanAllNonempty : List Bool :=
  famousPassages.map fun a => decide (a.german ≠ "")

/-- Number of passages attributed to a given work title. -/
def countByTitle (t : String) : List Aphorism → Nat
  | [] => 0
  | a :: rest => (if a.workGermanTitle = t then 1 else 0) + countByTitle t rest

/-- Every passage is attributed to a work in the corpus. -/
def passagesAllAttested : List Bool :=
  famousPassages.map fun a =>
    containsString a.workGermanTitle (allPublishedWorks.map Work.germanTitle)

theorem passages_count : famousPassages.length = 6 := rfl

set_option maxRecDepth 8192 in
theorem passages_german_nonempty :
    allTrue passagesGermanAllNonempty = true := rfl

set_option maxRecDepth 8192 in
theorem passages_all_attested :
    allTrue passagesAllAttested = true := rfl

set_option maxRecDepth 8192 in
/-- The *Götzendämmerung* title occurs among the passages' titles. -/
theorem twilight_title_present :
    containsString twilightOfIdols.germanTitle
      (famousPassages.map Aphorism.workGermanTitle) = true := rfl

set_option maxRecDepth 8192 in
/-- Exactly two passages are attributed to *Götzendämmerung*
    (Maxims and Arrows §§8 and 12). -/
theorem twilight_passages_both_attested :
    countByTitle twilightOfIdols.germanTitle famousPassages = 2 := rfl

set_option maxRecDepth 8192 in
/-- The first passage is the God-is-dead parable, *Die fröhliche
    Wissenschaft* (1882). -/
theorem passages_first :
    firstAphorism famousPassages = some
      { workGermanTitle := "Die fröhliche Wissenschaft"
        sectionRef := "§125"
        german := "Gott ist tot. Gott bleibt tot. Und wir haben ihn getötet."
        english := "God is dead. God remains dead. And we have killed him." } := rfl

set_option maxRecDepth 8192 in
/-- The last passage is the dynamite self-portrait, *Ecce Homo*
    (composed 1888, published 1908). -/
theorem passages_last :
    lastAphorism famousPassages = some
      { workGermanTitle := "Ecce Homo, wie man wird, was man ist"
        sectionRef := "Warum ich ein Schicksal bin, §1"
        german := "Ich bin kein Mensch, ich bin Dynamit."
        english := "I am not a man, I am dynamite." } := rfl

end Nietzsche
