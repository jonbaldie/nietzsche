/-
  The published output: bibliographic data.

  Scope (README §2 gives the full discussion).  The corpus covers
  Nietzsche's books, major philological studies, the 1871 private printing
  *Sokrates und die griechische Tragödie*, and the 1882 poem cycle
  *Idyllen aus Messina*, plus the substantial works composed before the
  January 1889 collapse whose first publication fell in the first
  posthumous wave (1893–1908) — including *Die Philosophie im tragischen
  Zeitalter*, which is unfinished (KSA: *unvollendete Schrift*) but was
  published after the collapse:
  * nine principal books first published 1872–1889 (`principalWorks`);
  * three book-length lifetime supplements (`supplements`): the second
    and third parts of the *Menschliches* series and its free-standing
    sequel *Morgenröthe*;
  * eight other lifetime publications (`otherLifetimeWorks`): the 1867–1873
    *Rheinisches Museum* philological studies, the 1869 inaugural lecture
    *Homer und die klassische Philologie*, the 1871 private printing
    *Sokrates und die griechische Tragödie*, and the 1882 journal poem
    cycle *Idyllen aus Messina*;
  * six works composed before the collapse and first published in
    1893–1908 (`postCollapseWorks`): the Basel lectures on education, the
    early essay *Die Philosophie im tragischen Zeitalter*, the 1873 essay
    *Über Wahrheit und Lüge*, and the three 1888 books.  Of these, only
    *Ecce Homo* (1908) is strictly posthumous (after his death).

  Occasional short periodical pieces, open letters, and book reviews (such
  as *Ein Neujahrswort an den Herausgeber der Wochenschrift „Im neuen
  Reich“*, 1873, or *Literarisches Centralblatt* reviews), correspondence,
  Nachlass notebooks, and unreleased prelectures are out of scope, as are
  translations.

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

def theognis : Work where
  germanTitle := "Zur Geschichte der Theognideischen Spruchsammlung"
  englishTitle := "On the History of the Theognidean Collection of Sayings"
  firstPublished := 1867
  composedEnd := 1867
  status := .lifetime
  phase := .early
  theses := [] -- Rheinisches Museum philological study

def betraege : Work where
  germanTitle := "Beiträge zur Kritik der griechischen Lyriker"
  englishTitle := "Contributions to the Criticism of the Greek Lyricists"
  firstPublished := 1868
  composedEnd := 1868
  status := .lifetime
  phase := .early
  theses := [] -- Rheinisches Museum philological study

def laertius : Work where
  germanTitle := "De Laertii Diogenis fontibus"
  englishTitle := "On the Sources of Diogenes Laertius"
  firstPublished := 1868 -- first instalment 1868 (continued 1869)
  composedEnd := 1869
  status := .lifetime
  phase := .early
  theses := [] -- Rheinisches Museum philological study (his dissertation)

def analecta : Work where
  germanTitle := "Analecta Laertiana"
  englishTitle := "Laertian Miscellany"
  firstPublished := 1870
  composedEnd := 1870
  status := .lifetime
  phase := .early
  theses := [] -- Rheinisches Museum philological study

def florentineTreatise : Work where
  germanTitle := "Der florentinische Tractat über Homer und Hesiod"
  englishTitle := "The Florentine Treatise on Homer and Hesiod"
  firstPublished := 1870
  composedEnd := 1873 -- published in the Rheinisches Museum in two instalments
  status := .lifetime
  phase := .early
  theses := [] -- study of the contest of Homer and Hesiod (Certamen)

def futureOfEducation : Work where
  germanTitle := "Gedanken über die Zukunft unserer Bildungsanstalten"
  englishTitle := "Thoughts on the Future of Our Educational Institutions"
  firstPublished := 1893 -- first serialized in *Das Magazin*; book edition 1896
  composedEnd := 1872
  status := .afterCollapse
  phase := .early
  theses := [] -- five Basel lectures (January–March 1872); a planned
  -- book publication (one of the projected five prefaces) never happened
  -- in his lifetime.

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
  theses := [.freeSpirit, .christianMoralityCritique]

def gayScience : Work where
  germanTitle := "Die fröhliche Wissenschaft"
  englishTitle := "The Gay Science"
  firstPublished := 1882
  composedEnd := 1882
  status := .lifetime
  phase := .middle
  theses := [.godIsDead, .eternalRecurrence, .amorFati, .herdMorality]

def sokrates : Work where
  germanTitle := "Sokrates und die griechische Tragödie"
  englishTitle := "Socrates and the Greek Tragedy"
  firstPublished := 1871
  composedEnd := 1871
  status := .lifetime
  phase := .early
  theses := [] -- Basel lecture, privately printed 1871 (Privatdruck)

def idyllsFromMessina : Work where
  germanTitle := "Idyllen aus Messina"
  englishTitle := "Idylls from Messina"
  firstPublished := 1882
  composedEnd := 1882
  status := .lifetime
  phase := .middle
  theses := [] -- eight Sicilian poems, first published in the journal
  -- *Internationale Monatsschrift* (May 1882); revised and reprinted as
  -- an appendix to *Die fröhliche Wissenschaft* (1887).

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

def tragicAge : Work where
  germanTitle := "Die Philosophie im tragischen Zeitalter der Griechen"
  englishTitle := "Philosophy in the Tragic Age of the Greeks"
  firstPublished := 1893 -- published posthumously from the Nachlass
  composedEnd := 1873
  status := .afterCollapse
  phase := .early
  theses := [] -- early treatise, abandoned by its author

def homerPhilology : Work where
  germanTitle := "Homer und die klassische Philologie"
  englishTitle := "Homer and Classical Philology"
  firstPublished := 1869 -- printed Basel 1869 (Basel holdings)
  composedEnd := 1869
  status := .lifetime
  phase := .early
  theses := [] -- Basel inaugural lecture (1869)

def truthAndLies : Work where
  germanTitle := "Über Wahrheit und Lüge im außermoralischen Sinne"
  englishTitle := "On Truth and Lies in the Nonmoral Sense"
  firstPublished := 1896
  composedEnd := 1873
  status := .afterCollapse
  phase := .early
  theses := [] -- essay of 1873, published by his sister in 1896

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
  All thirteen works first published 1872–1889, in first-publication order.
  *Götzendämmerung* was announced and with its publisher in autumn 1888,
  when he collapsed in January 1889, and appeared weeks later; the 1895 and
  1908 volumes (of which *Nietzsche contra Wagner* had been set in type
  but not issued) appear in `postCollapseWorks`, although the 1895 volumes
  were published during his biological lifetime.
-/
def worksPublished1872to1889 : List Work :=
  [birthOfTragedy, untimelyMeditations, humanAllTooHuman, assortedOpinions,
    wandererAndShadow, daybreak, gayScience, idyllsFromMessina,
    thusSpokeZarathustra, beyondGoodAndEvil, genealogyOfMorals,
    caseOfWagner, twilightOfIdols]

/-- Other lifetime publications, in first-publication order: the 1867–1873
    philological studies and the 1882 Messina idylls. -/
def otherLifetimeWorks : List Work :=
  [theognis, laertius, betraege, homerPhilology, analecta,
    florentineTreatise, sokrates, idyllsFromMessina]

/--
  Works composed before the collapse but first published after it (1893–1908).
  Everything except *Ecce Homo* appeared while he was alive but
  incapacitated (before his death in 1900); *Ecce Homo* alone is strictly
  posthumous.
-/
def postCollapseWorks : List Work :=
  [futureOfEducation, tragicAge, antichrist, nietzscheContraWagner,
    truthAndLies, ecceHomo]

/-- The full formalised corpus: twenty-six works, chronological. -/
def allPublishedWorks : List Work :=
  [theognis, laertius, betraege, homerPhilology, analecta,
    florentineTreatise, sokrates] ++ worksPublished1872to1889 ++ postCollapseWorks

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
