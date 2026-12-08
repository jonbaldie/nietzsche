# Nietzsche — a Lean 4 formalisation of Friedrich Nietzsche's philosophy

A single, zero-dependency Lean 4 repository formalising the philosophy of
Friedrich Nietzsche, grounded in his published output:

1. **Formalised Philosophy (`Nietzsche.Philosophy.*`)**: six structural Lean 4
   modules proving polymorphic, inductive, and relational theorems over
   value genealogy (*gut/schlecht* vs. *gut/böse*, irreversibility of
   revaluation, bad conscience, ascetic ideal), perspectivism and the collapse
   of two-world metaphysics, will to power (drive-hierarchy *Rangordnung*,
   decadence, sublimation vs. extirpation, unbounded self-overcoming),
   arbitrary-period eternal recurrence and *amor fati* vs. resignation and
   selective hedonism, the death of God / nihilism / immanent revaluation
   transition system, and Apollonian–Dionysian tragic aesthetics.
2. **Textual & Bibliographic Grounding (`Nietzsche.*`)**: 26 published works
   (1867–1908), life dates, chronology, three-period classification, internal
   structure of the major texts, first prominent appearances of thirteen
   theses, fourteen indexed doctrines, and six canonical German quotations.

No external dependencies.  All 182 theorems are kernel-checked in pure Lean 4
core (`lean-toolchain`: `4.36.0`) with zero `sorry`/`admit`/`axiom`
declarations.

```bash
lake build          # builds everything (pinned toolchain in lean-toolchain)
```

## 1. Layout

```
lean-toolchain              Lean 4.36.0 (pinned)
lakefile.toml               library target `Nietzsche`, no dependencies
Nietzsche.lean              root module, imports all
Nietzsche/
  Philosophy.lean           aggregator for the formalised philosophy layer
  Philosophy/
    Genealogy.lean          master/slave asymmetry, irreversibility of revaluation,
                            bad conscience, ascetic ideal (BGE §§195,260; GM I–III)
    Perspectivism.lean      affective objectivity (GM III §12), no view from
                            nowhere, collapse of the "true world" (TI)
    WillToPower.lean        drive-hierarchy (Rangordnung), decadence (CW §7),
                            sublimation vs. extirpation (TI), self-overcoming (Z II)
    EternalRecurrence.lean  arbitrary-period recurrence (∀ n > 0), demon's test
                            (GS §341), amor fati vs. resignation (GS §276, EH)
    Nihilism.lean           death of God, shadows of God (GS §108), passive vs.
                            active nihilism, immanent revaluation
    Aesthetics.lean         Apollonian–Dionysian tragic synthesis, Socratic turn
                            (BT §§1–15, 24)
  Basic.lean                core types (Work, Phase, Thesis, Date, Aphorism) + utils
  Corpus.lean               data: 26 works, part lists for the major texts
  Lifecycle.lean            life dates and arithmetic theorems
  Chronology.lean           ordering, distinctness, spans and gaps
  Phases.lean               three-period classification and partition theorems
  Theses.lean               first-appearance theorems for thirteen theses
  Structure.lean            part/section/aphorism counts for the major books
  Aphorisms.lean            six canonical quotations, each attributed to its work
  Concepts.lean             fourteen doctrines and concrete GM I trait table
  Arguments.lean            compact finite argument schemas (7-cycle, overcoming)
```

182 theorems (69 in `Nietzsche.Philosophy.*`, 113 in the corpus and grounding
modules).  There are no `sorry`/`admit`/`axiom` declarations anywhere; all
theorems depend only on standard Lean axioms (`propext`, `Quot.sound`) — not
even `Classical.choice`.

## 1b. Formalised Philosophy (`Nietzsche.Philosophy`)

Each module in `Nietzsche/Philosophy/` formalises structural arguments and
conceptual relations from a core pillar of Nietzsche's thought and links to
its attesting published works in `Nietzsche.Corpus`:

* **Genealogy (`Philosophy.Genealogy`)**: polymorphic master (*gut/schlecht*,
  primary affirmation) vs. slave (*gut/böse*, reactive negation) valuations
  over any trait space `α`.  Proves `slave_eq_revalue_master`,
  `master_never_evil`, `slave_never_bad`, `master_slave_disagree_everywhere`,
  and non-involutivity of the 3-valued revaluation operator
  (`revalue_not_involutive`, `revalue_never_produces_bad`).  Models the
  *GM* II §16 → *GM* III §§15, 28 state transitions: social enclosure turns
  instincts inward while preserving active willing
  (`enclosure_internalises_while_instincts_still_act`), uninterpreted suffering
  collapses willing (`collapseWithoutMeaning`), and priestly redirection of
  existing external *ressentiment* into guilt preserves willing and averts
  collapse (`priestly_redirection_preserves_willing`,
  `priestly_redirection_cannot_revive_extinguished`,
  `priestly_redirection_requires_ressentiment`,
  `ascetic_ideal_averts_collapse`).
* **Perspectivism (`Philosophy.Perspectivism`)**: perspectival systems over
  arbitrary domains, perspectives, and features.  Proves monotonicity of
  affective objectivity (`objectivity_monotone`, *GM* III §12), union-additivity
  (`objectivity_union`), strict enrichment under novel perspectives
  (`objectivity_strictly_enriched`), `no_view_from_nowhere`, and
  `no_single_perspective_complete` under complementarity (`HasBlindSpots`).
  Models all six stages of *TI* "How the 'True World' Finally Became a Fable"
  with distinct structural `FableProfile`s (`fable_stages_distinct`) including
  Stage 4's `known = false` (`positivism_unattained_unknown_nonobligating`),
  proves the general relational-contrast law
  (`abolishing_true_world_eliminates_apparent`), and proves that enforcing
  two-world coherence carries Stage 5 directly to Stage 6
  (`stage5_coherence_transition_yields_stage6`).
* **Will to Power (`Philosophy.WillToPower`)**: psyche as a social structure of
  drives (*BGE* §§12, 19) with `effectiveStrength` (extirpated drives always
  contribute 0, cannot be revived by sublimation, and cannot block a living
  commander: `sublimate_cannot_revive_extirpated`,
  `extirpated_cannot_block_living_commander`).  Proves
  `sublimate_preserves_vitality`, `extirpate_strictly_reduces_vitality`, and
  `sublimate_dominates_extirpate` (*TI* "Morality as Anti-Nature" §§1, 3);
  index-based uniqueness of a living commanding drive (`commander_index_unique`),
  non-well-orderedness of duplicates and arbitrary tied maxima
  (`duplicate_drives_not_wellOrdered`, `tied_max_drives_not_wellOrdered`), and
  part-vs-whole decadence (`autonomous_parts_are_decadent`, *CW* §7); plus
  iterated self-overcoming (`overcomeAll_eq_add_sum`,
  `overcomeAll_strictly_increases`, `overcomeAll_unbounded`, *Z* II, *BGE* §13).
* **Eternal Recurrence & *Amor Fati* (`Philosophy.EternalRecurrence`)**:
  connects (A) arbitrary-period finite recurrence (`∀ n > 0`,
  `recurrence_after_period`, `recurrence_infinitely_often`, `cycleStep_ne_self`)
  to (B) sequence-preserving recurrence of a `LifeHistory` (`recurringAt`,
  `recurringAt_period`, `recurringAt_preserves_order`, *GS* §341 "in the same
  succession and sequence") and (C) the demon's test, causal-cycle
  entanglement (*Z* IV §10: derived from local one-step causal dependence
  `RespectsLocalCause` + `cycle_reaches_all` via `local_cause_propagates`,
  proving `affirming_one_joy_entails_affirming_all_suffering` and
  `selective_violates_local_cause`), and the three-way separation of
  `amorFati`, `resignation`, and `concealment` over necessary moments
  (`amorFati_resignation_concealment_hierarchy`, *EH* "Why I Am So Clever" §10).
* **Nihilism & Revaluation (`Philosophy.Nihilism`)**: cultural value-grounding
  transition system combining published diagnoses (*GS* §§108–109, 125, 343;
  *Z* Prologue §5; *GM* III; *TI*) with the explicit *active*/*passive*
  nihilism distinction from *Nachlass* 1887, `9[35]` (KSA 12, p. 350).  Proves
  `shadowOfGod_incoherent`, path-quantified irreversibility
  (`no_path_returns_to_transcendent`), and path-level necessity of active
  nihilism before revaluation (`every_path_to_revaluation_visits_active`).
* **Aesthetics (`Philosophy.Aesthetics`)**: Attic tragedy as Apollonian–Dionysian
  synthesis (*BT* §§1–15) and *BT* §24 aesthetic justification via pleasure in
  dissonance (`justifiesViaDissonance`), proving
  `dissonance_justification_requires_tragedy`,
  `dissonance_justification_strictly_stronger`, and
  `socratic_turn_destroys_tragedy_and_justification`.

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
| Appointed to Basel professorship (February 1869; duties begun April 1869) | `ageAt born baselAppointment = 24` | `age_at_basel` |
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
| Christian-morality critique | *Morgenröthe* (Daybreak, §68) | 1881 |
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
* **Value-systems as functions** (Genealogy I, concrete 8-trait instance):
  the master's and slave's valuations over an eight-trait ontology, with
  `slave = revalue ∘ master` and bridge theorems
  (`masterValuation_instantiates_genealogy`,
  `slaveValuation_instantiates_genealogy`) proving that the concrete table
  instantiates the polymorphic model in `Philosophy.Genealogy`.
* **Concrete instantiations (`Arguments.lean`)**: instantiates the general
  `Philosophy.EternalRecurrence` theorems on a 7-moment cycle and a concrete
  mixed `LifeHistory`, plus the three-step overcoming preorder (`Man`,
  `overcomes`) for which the Übermensch overcomes all human types and the
  Last Man none but himself.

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

* **Proved:**
  * *Philosophy layer (`Nietzsche.Philosophy.*`)*: the structural, algebraic,
    order-theoretic, and transition-system properties of the six formalised
    pillars — e.g. non-involutivity of slave revaluation, monotonicity and
    incompleteness of perspectival objectivity, collapse of the two-world
    contrast, preservation of vitality under sublimation vs. loss under
    extirpation, uniqueness of a commanding drive, arbitrary-period recurrence
    (`∀ n > 0`), strict separation of *amor fati* from resignation and
    selective hedonism, irreversibility of the death of God, necessity of
    active nihilism before revaluation, and destruction of Attic tragedy under
    the Socratic turn.
  * *Textual/bibliographic layer (`Nietzsche.*`)*: internal consistency of the
    26-work corpus — chronological ordering, distinct titles, publication gaps,
    phase partitions, thesis attestations, life-date arithmetic, and source
    attestations linking every philosophy module to its primary works.
* **Not proved:** any historical or interpretive claim as empirical/exegetical
  truth.  Bibliographic entries are *data* (`Nietzsche.Corpus`), and formal
  philosophical models capture explicit structural reconstructions of
  Nietzsche's positions rather than exhaustive exegesis.

## 10. Building and checking

```bash
lake build                                   # full build
rm -rf .lake && lake build                   # clean build
grep -rn -E '\bsorry\b|\badmit\b|\baxiom\b' Nietzsche.lean Nietzsche/   # must print nothing
```

The project has no dependencies beyond Lean core, so builds work offline.
