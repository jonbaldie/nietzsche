/-
  The published output: bibliographic data.

  Scope (README §2 gives the full discussion):
  * nine principal books first published 1872–1889 (`principalWorks`);
  * three book-length lifetime supplements (`supplements`): the second
    and third parts of the *Menschliches* series and its free-standing
    sequel *Morgenröthe*; the 1882 *Idyllen aus Messina* are journal
    publications and out of scope.
  * three works written before the January 1889 collapse but first
    published after it (`postCollapseWorks`); of these, only *Ecce Homo*
    is strictly posthumous (after his death).

  Lectures, the unpublished essay on truth and lies, the Nachlass,
  correspondence, journal publications (e.g. *Idyllen aus Messina*, 1882)
  and all translations are out of scope and recorded nowhere in this data.

  Years are first-publication years in the original German.  Thesis
  attributions are interpretive and non-exhaustive (see `Nietzsche.Theses`).
-/

import Nietzsche.Basic

namespace Nietzsche

def birthOfTragedy : Work where
  germanTitle := "Die Geburt der Tragödie aus dem Geiste der Musik"
  englishTitle := "The Birth of Tragedy"
  firstPublished := 1872
  composedEnd := 1871 -- print manuscript completed 1871; 1872 is the imprint year
  status := .lifetime
  phase := .early
  theses := [.apollonianDionysian]

def untimelyMeditations : Work where
  germanTitle := "Unzeitgemäße Betrachtungen"
  englishTitle := "Untimely Meditations"
  firstPublished := 1873
  composedEnd := 1876
  status := .lifetime
  phase := .early
  theses := [] -- cultural polemic; none of the thirteen theses in isolation

def assortedOpinions : Work where
  germanTitle := "Vermischte Meinungen und Sprüche"
  englishTitle := "Assorted Opinions and Maxims"
  firstPublished := 1879
  composedEnd := 1879
  status := .lifetime
  phase := .middle
  theses := [.freeSpirit]

def humanAllTooHuman : Work where
  germanTitle := "Menschliches, Allzumenschliches"
  englishTitle := "Human, All Too Human"
  firstPublished := 1878
  composedEnd := 1878
  status := .lifetime
  phase := .middle
  theses := [.freeSpirit]

def wandererAndShadow : Work where
  germanTitle := "Der Wanderer und sein Schatten"
  englishTitle := "The Wanderer and His Shadow"
  firstPublished := 1880
  composedEnd := 1879 -- composed and set in type 1879; 1880 is the imprint year
  status := .lifetime
  phase := .middle
  theses := [.freeSpirit]

def daybreak : Work where
  germanTitle := "Morgenröthe"
  englishTitle := "Daybreak"
  firstPublished := 1881
  composedEnd := 1881
  status := .lifetime
  phase := .middle
  theses := [.freeSpirit]

def gayScience : Work where
  germanTitle := "Die fröhliche Wissenschaft"
  englishTitle := "The Gay Science"
  firstPublished := 1882
  composedEnd := 1882
  status := .lifetime
  phase := .middle
  theses := [.godIsDead, .eternalRecurrence, .amorFati]

def thusSpokeZarathustra : Work where
  germanTitle := "Also sprach Zarathustra"
  englishTitle := "Thus Spoke Zarathustra"
  firstPublished := 1883
  composedEnd := 1885
  status := .lifetime
  phase := .mature
  theses := [.overman, .eternalRecurrence, .willToPower, .christianMoralityCritique]

def beyondGoodAndEvil : Work where
  germanTitle := "Jenseits von Gut und Böse"
  englishTitle := "Beyond Good and Evil"
  firstPublished := 1886
  composedEnd := 1886
  status := .lifetime
  phase := .mature
  theses := [.willToPower, .masterSlaveMorality, .perspectivism, .herdMorality,
    .freeSpirit, .ressentiment]

def genealogyOfMorals : Work where
  germanTitle := "Zur Genealogie der Moral"
  englishTitle := "On the Genealogy of Morals"
  firstPublished := 1887
  composedEnd := 1887
  status := .lifetime
  phase := .mature
  theses := [.masterSlaveMorality, .ressentiment, .christianMoralityCritique,
    .nihilism, .herdMorality]

def caseOfWagner : Work where
  germanTitle := "Der Fall Wagner"
  englishTitle := "The Case of Wagner"
  firstPublished := 1888
  composedEnd := 1888
  status := .lifetime
  phase := .mature
  theses := [] -- applied polemic; see README §6

def twilightOfIdols : Work where
  germanTitle := "Götzendämmerung, oder, Wie man mit dem Hammer philosophiert"
  englishTitle := "Twilight of the Idols"
  firstPublished := 1889
  composedEnd := 1888
  status := .afterCollapse
  phase := .mature
  theses := [.amorFati, .willToPower, .herdMorality]

def antichrist : Work where
  germanTitle := "Der Antichrist"
  englishTitle := "The Antichrist"
  firstPublished := 1895
  composedEnd := 1888
  status := .afterCollapse
  phase := .mature
  theses := [.christianMoralityCritique, .nihilism]

def nietzscheContraWagner : Work where
  germanTitle := "Nietzsche contra Wagner"
  englishTitle := "Nietzsche contra Wagner"
  firstPublished := 1895
  composedEnd := 1888
  status := .afterCollapse
  phase := .mature
  theses := -- writings collected and published while he was incapacitated
    []

def ecceHomo : Work where
  germanTitle := "Ecce Homo, wie man wird, was man ist"
  englishTitle := "Ecce Homo"
  firstPublished := 1908
  composedEnd := 1888
  status := .posthumous
  phase := .mature
  theses := [.amorFati, .godIsDead]

/-- The nine principal books, in first-publication order. -/
def principalWorks : List Work :=
  [birthOfTragedy, untimelyMeditations, humanAllTooHuman, gayScience,
    thusSpokeZarathustra, beyondGoodAndEvil, genealogyOfMorals, caseOfWagner,
    twilightOfIdols]

/-- Book-length lifetime supplements, in first-publication order: the second
    and third parts of the *Menschliches* series (1879, 1880) and its
    free-standing sequel (1881). -/
def supplements : List Work :=
  [assortedOpinions, wandererAndShadow, daybreak]

/--
  All twelve works first published 1872–1889, in first-publication order.
  *Götzendämmerung* was announced and with its publisher in autumn 1888,
  when he collapsed in January 1889, and appeared weeks later; the 1895 and
  1908 volumes (of which *Nietzsche contra Wagner* had been set in type
  but not issued) appear in `postCollapseWorks`, although the 1895 volumes
  were published during his biological lifetime.
-/
def worksPublished1872to1889 : List Work :=
  [birthOfTragedy, untimelyMeditations, humanAllTooHuman, assortedOpinions,
    wandererAndShadow, daybreak, gayScience,
    thusSpokeZarathustra, beyondGoodAndEvil, genealogyOfMorals, caseOfWagner,
    twilightOfIdols]

/--
  Works composed before the collapse but first published after it (1895–1908).
  *Der Antichrist* and *Nietzsche contra Wagner* appeared while he was alive
  but incapacitated; *Ecce Homo* alone is strictly posthumous.
-/
def postCollapseWorks : List Work :=
  [antichrist, nietzscheContraWagner, ecceHomo]

/-- The full formalised corpus: fifteen works, chronological. -/
def allPublishedWorks : List Work :=
  worksPublished1872to1889 ++ postCollapseWorks

/-- First-publication years of a list of works. -/
def pubYears (ws : List Work) : List Nat :=
  ws.map Work.firstPublished

/-- Composition-end years of a list of works. -/
def composedYears (ws : List Work) : List Nat :=
  ws.map Work.composedEnd

/-- The four meditations of *Unzeitgemäße Betrachtungen*. -/
def untimelyParts : List SubWork :=
  [{ title := "David Strauss, der Bekenner und der Schriftsteller", year := 1873 },
   { title := "Vom Nutzen und Nachtheil der Historie für das Leben", year := 1874 },
   { title := "Schopenhauer als Erzieher", year := 1874 },
   { title := "Richard Wagner in Bayreuth", year := 1876 }]

/-- The four parts of *Also sprach Zarathustra*. -/
def zarathustraParts : List SubWork :=
  [{ title := "Erster Teil", year := 1883 },
   { title := "Zweiter Teil", year := 1883 },
   { title := "Dritter Teil", year := 1884 },
   { title := "Vierter Teil", year := 1885 }]

/-- The three treatises of *Zur Genealogie der Moral*. -/
def genealogyTreatises : List SubWork :=
  [{ title := "Gut und Böse, Gut und Schlecht", year := 1887 },
   { title := "Schuld, schlechtes Gewissen und Verwandtes", year := 1887 },
   { title := "Was bedeuten asketische Ideale?", year := 1887 }]

end Nietzsche
