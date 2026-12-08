# Nietzsche — a Lean 4 formalisation of the published output

A single Lean 4 repository formalising Friedrich Nietzsche's published
output: his book-length works, their chronology, his life dates, the
conventional three-period classification, the internal structure of the
major texts, the first prominent public appearance of thirteen
philosophical theses, and six canonical quotations.

No external dependencies.  The whole project is kernel-checked finite
data plus `rfl`/`decide` proofs over it.

```bash
lake build          # builds everything (pinned toolchain in lean-toolchain)
```

## 1. Layout

```
lean-toolchain              Lean 4.36.0 (pinned)
lakefile.toml               library target `Nietzsche`, no dependencies
Nietzsche.lean              root module, imports all
Nietzsche/
  Basic.lean       core types (Work, Phase, Thesis, Date, Aphorism) + list utils
  Corpus.lean      data: 26 works, part lists for the major texts
  Lifecycle.lean   life dates and arithmetic theorems
  Chronology.lean  ordering, distinctness, spans and gaps
  Phases.lean      three-period classification and partition theorems
  Theses.lean      first-appearance theorems for thirteen theses
  Structure.lean   part/section/aphorism counts for the major books
  Aphorisms.lean   six canonical quotations, each attributed to its work
  Concepts.lean     the fourteen doctrines, value-system models (GM I)
  Arguments.lean    argument schemas: eternal recurrence, amor fati,
                    the overcoming order (Zarathustra)
```

111 theorems.  There are no `sorry`/`admit`/`axiom` declarations anywhere;
all theorems depend only on standard axioms (`propext`, `Quot.sound`).

## 2. Scope

| Group | Count | First publication |
| --- | ---: | --------------- |
| Principal books (`principalWorks`) | 9 | 1872–1889 |
| Lifetime supplements (`supplements`) | 3 | 1879–1881 |
| Other lifetime publications (`otherLifetimeWorks`) | 8 | 1867–1882 |
| Composed before the collapse, published 1893–1908 (`postCollapseWorks`) | 6 | 1893–1908 |
| Total (`allPublishedWorks`) | 26 | 1867–1908 |

**Principal books** are the nine titles that make up the standard
Nietzsche canon.  **Lifetime supplements** are book-length works published
while he was competent but usually shelved with their parent volume:
the second and third parts of the *Menschliches* series and its
free-standing sequel *Morgenröthe*.  **Other lifetime publications**
are the 1867–1873 *Rheinisches Museum* philological studies (including
the Florentine-treatise study of the contest of Homer and Hesiod, in two
instalments, 1870 and 1873), the 1869 inaugural lecture *Homer und die
klassische Philologie*, the 1871 private printing *Sokrates und die
griechische Tragödie*, and the 1882 journal poem cycle *Idyllen aus
Messina*.  (Public lectures whose first printings appeared only long
after 1908 are unreleased prelectures under the scope rule: e.g. *Das
griechische Musikdrama*, delivered 1870, first printed 1926.)  **Post-collapse works** are substantial works composed before
the January 1889 collapse and first published in 1893–1908: the Basel
lectures on education (delivered 1872, first serialized 1893), *Die
Philosophie im tragischen Zeitalter* (1873, unfinished / KSA
*unvollendete Schrift*; 1893), *Über Wahrheit und
Lüge* (1873; 1896), and the three 1888 books.  Only *Ecce Homo* (1908) is
strictly posthumous.

In scope, therefore, are Nietzsche's books, major philological studies,
the 1871 private printing *Sokrates und die griechische Tragödie*, the
1882 poem cycle *Idyllen aus Messina*, and the substantial works he
composed before the collapse and published in the first posthumous wave
(1893–1908).  Out of scope: occasional short periodical pieces, open
letters, and book reviews (such as *Ein Neujahrswort an den Herausgeber
der Wochenschrift „Im neuen Reich“*, 1873, or *Literarisches Centralblatt*
reviews), correspondence, the Nachlass notebooks, unreleased prelectures,
and translations.  German originals are primary; English titles are given
for reference.

## 3. Life dates

All dates below are encoded in `Nietzsche.Lifecycle`; the ages are
*theorems*, computed by `ageAt` (completed years).

| Event | Date | Theorem |
| --- | ---- | ------- |
| Born, Röcken | 15 October 1844 | — |
| Basel professorship taken up (February 1869) | `ageAt born baselAppointment = 24` | `age_at_basel` |
| Resigned the Basel chair | 1879 (10 calendar years) | `professor_tenure_years` |
| Collapse, Turin | January 1889 (traditionally 3 January) | `age_at_collapse` (44) |
| Died, Weimar | 25 August 1900 | `age_at_death` (55) |

The horse anecdote attached to the collapse is legend and is not
formalised.  February/January days are inexact by days only; any day in
those months yields the same completed ages.

## 4. Bibliography

First-publication years are German originals.  `1872–1889` titles were
published while he was competent, with one edge case noted below.

| # | German title | English title | 1st publ. | Composed | Phase |
| --- | --- | --- | ---: | ---: | --- |
| 1 | *Zur Geschichte der Theognideischen Spruchsammlung* | On the History of the Theognidean Collection of Sayings | 1867 | 1867 | Early |
| 2 | *De Laertii Diogenis fontibus* | On the Sources of Diogenes Laertius | 1868 | 1869 | Early |
| 3 | *Beiträge zur Kritik der griechischen Lyriker* | Contributions to the Criticism of the Greek Lyricists | 1868 | 1868 | Early |
| 4 | *Homer und die klassische Philologie* | Homer and Classical Philology | 1869 | 1869 | Early |
| 5 | *Analecta Laertiana* | Laertian Miscellany | 1870 | 1870 | Early |
| 6 | *Der florentinische Tractat über Homer und Hesiod* | The Florentine Treatise on Homer and Hesiod | 1870 | 1873 | Early |
| 7 | *Sokrates und die griechische Tragödie* | Socrates and the Greek Tragedy | 1871 | 1871 | Early |
| 8 | *Die Geburt der Tragödie aus dem Geiste der Musik* | The Birth of Tragedy | 1872 | 1871 | Early |
| 9 | *Unzeitgemäße Betrachtungen* | Untimely Meditations | 1873 | 1876 | Early |
| 10 | *Menschliches, Allzumenschliches* | Human, All Too Human | 1878 | 1878 | Middle |
| 11 | *Vermischte Meinungen und Sprüche* | Assorted Opinions and Maxims | 1879 | 1879 | Middle |
| 12 | *Der Wanderer und sein Schatten* | The Wanderer and His Shadow | 1880 | 1879 | Middle |
| 13 | *Morgenröthe* | Daybreak | 1881 | 1881 | Middle |
| 14 | *Die fröhliche Wissenschaft* | The Gay Science | 1882 | 1882 | Middle |
| 15 | *Idyllen aus Messina* | Idylls from Messina | 1882 | 1882 | Middle |
| 16 | *Also sprach Zarathustra* | Thus Spoke Zarathustra | 1883 | 1885 | Mature |
| 17 | *Jenseits von Gut und Böse* | Beyond Good and Evil | 1886 | 1886 | Mature |
| 18 | *Zur Genealogie der Moral* | On the Genealogy of Morals | 1887 | 1887 | Mature |
| 19 | *Der Fall Wagner* | The Case of Wagner | 1888 | 1888 | Mature |
| 20 | *Götzendämmerung, oder, Wie man mit dem Hammer philosophiert* | Twilight of the Idols | 1889 | 1888 | Mature |
| 21 | *Gedanken über die Zukunft unserer Bildungsanstalten* | Thoughts on the Future of Our Educational Institutions | 1893 | 1872 | Early |
| 22 | *Die Philosophie im tragischen Zeitalter der Griechen* | Philosophy in the Tragic Age of the Greeks | 1893 | 1873 | Early |
| 23 | *Der Antichrist* | The Antichrist | 1895 | 1888 | Mature |
| 24 | *Nietzsche contra Wagner* | Nietzsche contra Wagner | 1895 | 1888 | Mature |
| 25 | *Über Wahrheit und Lüge im außermoralischen Sinne* | On Truth and Lies in the Nonmoral Sense | 1896 | 1873 | Early |
| 26 | *Ecce Homo, wie man wird, was man ist* | Ecce Homo | 1908 | 1888 | Mature |

Imprint-vs-composition notes: *Die Geburt der Tragödie* was composed in
1871 (print manuscript completed late 1871) with an 1872 imprint, and
*Der Wanderer und sein Schatten* was composed in 1879 with an 1880
imprint.  `firstPublished` is the imprint year throughout.

Two edge cases are formalised explicitly rather than smoothed over:

* ***Götzendämmerung* (published in 1889, within weeks of the collapse;
  the exact day is not stated uniformly across reference works)**
  appeared after the January collapse; it was completed and with the
  publisher, which is why it is counted among the books of his lifetime.
  In the data its status is `afterCollapse` and
  `firstPublished = collapse.year`.
* ***Der Antichrist* and *Nietzsche contra Wagner* (1895)** appeared
  while he was alive but incapacitated (he died in 1900); only
  ***Ecce Homo* (1908)** is strictly posthumous.  All three were
  composed by 1888 (`post_collapse_works_composed_before_collapse`).

## 5. Phases

With cut-points around 1876 and 1882: Early 1872–1876, Middle 1878–1882,
Mature 1883–1889.  Counts: principal books 2/2/5, full 1872–1889
corpus 2/6/5 (the Messina idylls are middle).  The classification is proved total (every work has exactly one
phase) and period-ordered (`early_before_middle`, `middle_before_mature`).
Other periodisations exist (e.g. treating *Die fröhliche Wissenschaft*
as the first mature work); the boundary conventions are documented in the
module header and are not facts.

## 6. Theses

Thirteen theses are formalised as an inductive alphabet.  Key
first-prominent-appearance theorems:

| Thesis | First prominent in | Year |
| ------ | ------------------ | ---: |
| Apollonian/Dionysian | *Die Geburt der Tragödie* | 1872 |
| Free spirit | *Menschliches, Allzumenschliches* | 1878 |
| God is dead | *Die fröhliche Wissenschaft* | 1882 |
| Eternal recurrence | *Die fröhliche Wissenschaft* | 1882 |
| Amor fati | *Die fröhliche Wissenschaft* | 1882 |
| Übermensch | *Also sprach Zarathustra* | 1883 |
| Will to power | *Also sprach Zarathustra* | 1883 |
| Christian-morality critique | *Also sprach Zarathustra* | 1883 |
| Master–slave morality | *Jenseits von Gut und Böse* | 1886 |
| Ressentiment | *Jenseits von Gut und Böse* | 1886 |
| Perspectivism | *Jenseits von Gut und Böse* | 1886 |
| Herd morality | *Die fröhliche Wissenschaft* (Book III, §116) | 1882 |
| Nihilism (systematic) | *Zur Genealogie der Moral* | 1887 |

This mapping is **interpretive and non-exhaustive**: it records first
*prominent* appearances, so e.g. master morality is previewed aphoristically
before BGE §260-style formulations, and precursors of any thesis may exist
in works assigned `theses := []`.  Theorems assert ordering facts *within*
this encoding (`god_is_dead_before_overman`, etc.), which is the strongest
claim the formalisation makes.

## 6b. Philosophy layer (Concepts + Arguments)

Beyond the bibliography, the repo formalises the *philosophy* as formal
objects over the corpus:

* **Fourteen doctrines** (`Concepts.lean`): Apollonian, Dionysian,
  Socratic optimism, slave/master morality, ressentiment, will to power,
  eternal recurrence, amor fati, Übermensch, perspectivism, God is dead,
  herd morality, genealogy — each assigned a phase and a first work in the
  corpus.
* **Value-systems as functions** (Genealogy I, toy model): the master's and
  slave's valuations over an eight-trait ontology, with the proved identity
  `slave = revalue ∘ master` — the slave revolt as a literal function
  composition.
* **Eternal recurrence** (`Arguments.lean`): a seven-moment life cycle with
  the proved return theorem `recCycle step x = x` for every moment.
* **Amor fati**: identity operator (proved fixed point and idempotence).
* **The overcoming order**: a reflexive, transitive relation for which the
  Übermensch provably overcomes all human types and the Last Man none but
  himself.

The trait model and phase assignments are interpretive (see §9); what is
proved is that these formal objects satisfy their stated properties.

## 7. Famous passages

Six quotations (`famousPassages`), each with work and section: the
God-is-dead parable (GS §125), the eternal-recurrence thought experiment
(GS §341, abridged), the monsters aphorism (BGE §146), "What does not
kill me makes me stronger" (*Götzendämmerung*, Sprüche und Pfeile §8),
the why/how aphorism (§12), and "I am not a man, I am dynamite"
(*Ecce Homo*, Warum ich ein Schicksal bin §1).  The theorem
`passages_all_attested` proves every passage's work title is in the corpus.

## 8. Structure counts

Standard numbers for commonly cited editions (see `Nietzsche.Structure`):

* *Die Geburt der Tragödie*: 25 sections.
* *Unzeitgemäße Betrachtungen*: 4 meditations (1873, 1874, 1874, 1876).
* *Menschliches, Allzumenschliches*: 638 aphorisms.
* *Die fröhliche Wissenschaft* (1887 ed.): 5 books, 383 aphorisms.
* *Also sprach Zarathustra*: 4 parts (1883, 1883, 1884, 1885).
* *Jenseits von Gut und Böse*: 9 parts, 296 aphorisms.
* *Zur Genealogie der Moral*: 3 treatises (1887).
* Aphoristic total (Human + Gay Science + Beyond): 1317.

Numbering varies slightly by edition; the theorems pin the encoded
numbers and their arithmetic, not the underlying scholarship.

## 9. What is proved — and what is not

* **Proved:** the encoded corpus is internally consistent — chronologically
  ordered, titles distinct, gaps as computed (principal books: first
  max gap 5, activity max gap 4; with supplements: 5 and 2), phases
  partition the corpus, every thesis is attested, life-date arithmetic
  is correct, the slave valuation is exactly the revaluation of the
  master's (every trait case), and the seven-step recurrence returns to
  its start for every moment.
* **Not proved:** any historical claim itself.  Bibliographic facts are
  *data* (`Nietzsche.Corpus`); the theorems certify that the formalisation
  hangs together.  Thesis attributions are interpretive (§6).

## 10. Building and checking

```bash
lake build                                   # full build
rm -rf .lake && lake build                   # clean build
grep -rn -E '\bsorry\b|\badmit\b|\baxiom\b' Nietzsche.lean Nietzsche/   # must print nothing
```

The project has no dependencies beyond Lean core, so builds work offline.
