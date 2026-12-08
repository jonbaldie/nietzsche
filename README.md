# Nietzsche in Lean 4

A zero-dependency Lean 4 formalisation of core structural arguments in
Friedrich Nietzsche's philosophy, paired with an encoded bibliographic corpus
of 26 selected works.

- **Formalised Philosophy (`Nietzsche.Philosophy.*`)** — 6 modules, **69 theorems**
  (63 structural philosophy theorems and 6 corpus source-title checks)
  formalising value genealogy, perspectivism, will to power, eternal recurrence
  and *amor fati*, nihilism and revaluation, and tragic aesthetics.
- **Bibliographic & Concrete Grounding (`Nietzsche.*`)** — **113 theorems**
  (92 internal-consistency theorems over 26 encoded works, life dates,
  chronology, phase partitions, book structure counts, 13 thesis tags, and 6
  canonical passages, plus 21 theorems in `Concepts.lean` and `Arguments.lean`
  including concrete instantiations and bridges).

All **182 theorems** are kernel-checked in Lean 4 core (`4.36.0`, pinned in
`lean-toolchain`) with zero external packages, zero `sorry`/`admit`/`axiom`
declarations, and axiom dependencies limited to `propext` and `Quot.sound` (no
`Classical.choice`).

```bash
lake build
```

## 1. Formalised Philosophy (`Nietzsche.Philosophy`)

Each module models structural relations from a core area of Nietzsche's thought
and links to its primary works in `Nietzsche.Corpus`.

| Module | Primary Texts | What Is Formalised |
| --- | --- | --- |
| `Philosophy.Genealogy` | *Beyond Good and Evil* §§195, 260; *On the Genealogy of Morals* I–III | Polymorphic master (*gut/schlecht*) vs. slave (*gut/böse*) valuation over any trait space; non-involutivity of revaluation; *Genealogy* II §16 → III §§15, 28 transitions where guarded priestly redirection of existing external *ressentiment* preserves active willing via guilt without reviving an extinguished will. |
| `Philosophy.Perspectivism` | *On the Genealogy of Morals* III §12; *Beyond Good and Evil* §§2, 34; *Twilight of the Idols* ("How the 'True World' Finally Became a Fable") | Affective objectivity (monotonicity, union-additivity, strict enrichment, no view from nowhere, and incompleteness of any single perspective under complementarity); six distinct *Twilight* Fable profiles, a general two-world coherence law, and the Stage 5 → Stage 6 coherence transition. |
| `Philosophy.WillToPower` | *Beyond Good and Evil* §§12, 13, 19, 36; *Thus Spoke Zarathustra* II; *Twilight of the Idols* ("Morality as Anti-Nature" §§1, 3); *The Case of Wagner* §7 | Drive-system with `effectiveStrength` (extirpated drives contribute 0, cannot be revived by sublimation, and do not prevent a living aligned drive from commanding); vitality preservation under sublimation vs. strict loss when extirpating a living drive; index-based commander uniqueness, tied-maxima and part-vs-whole decadence; unbounded iterated self-overcoming (`overcomeAll`). |
| `Philosophy.EternalRecurrence` | *The Gay Science* §§276, 341; *Thus Spoke Zarathustra* III, IV §10; *Ecce Homo* ("Why I Am So Clever" §10) | Finite-cycle periodicity (`∀ n > 0`) and non-stasis (`n ≥ 2`); sequence-preserving `LifeHistory` recurrence (`recurringAt`); causal-cycle entanglement derived from local one-step dependence plus cyclic reachability; three-way separation of *amor fati*, resignation, and concealment on any life containing a necessary moment. |
| `Philosophy.Nihilism` | *The Gay Science* §§108–109, 125, 343; *Thus Spoke Zarathustra* Prol. §5; *On the Genealogy of Morals* III; *Twilight of the Idols*; *Nachlass* 1887 `9[35]` (KSA 12:350) | Cultural value-grounding graph (`transcendentGrounded` → `shadowOfGod` → `passiveNihilism` → `activeNihilism` → `revaluation`, with a direct `shadowOfGod` → `activeNihilism` edge); incoherence of `shadowOfGod`, path-quantified irreversibility of the death of God, and path-level necessity of visiting `activeNihilism` from any pre-revaluation state (`s ≠ .revaluation`). |
| `Philosophy.Aesthetics` | *The Birth of Tragedy* §§1–15, 24 | Attic tragedy as Apollonian–Dionysian synthesis without Socratic suppression; §24 aesthetic justification (`justifiesViaDissonance`, strictly stronger than `isAtticTragedy` via `pleasureInDissonance`); destruction of both under `applySocraticTurn`. |

Two concrete bridge modules connect the philosophy layer to finite examples:
- `Nietzsche/Concepts.lean` indexes 14 doctrines and proves its 8-trait *Genealogy* I
  valuation table and `tragicUnion` instantiate `Philosophy.Genealogy` and
  `Philosophy.Aesthetics`.
- `Nietzsche/Arguments.lean` instantiates `Philosophy.EternalRecurrence` on a
  7-cycle and a concrete mixed `LifeHistory`, and defines a 3-element
  overcoming preorder (`ubermensch` overcomes `man` overcomes `lastMan`).

## 2. Bibliographic & Textual Grounding (`Nietzsche.*`)

`Nietzsche/Corpus.lean` encodes a curated selection of **26 works** (1867–1908):

| Group | Count | Encoded years |
| --- | ---: | --- |
| Principal books (`principalWorks`) | 9 | 1872–1889 |
| Lifetime supplements (`supplements`) | 3 | 1879–1881 |
| Other lifetime publications (`otherLifetimeWorks`) | 8 | 1867–1882 |
| Later post-collapse publications (`postCollapseWorks`) | 6 | 1893–1908 |
| **Total (`allPublishedWorks`)** | **26** | **1867–1908** |

- **Scope:** Includes Nietzsche's 9 principal books (including *Twilight of the
  Idols*, 1889, encoded with `status := .afterCollapse`), 3 lifetime
  supplements (*Vermischte Meinungen*, *Der Wanderer*, *Morgenröthe*), 8
  earlier/shorter lifetime publications (1867–1873 philological studies, the 1869
  Basel inaugural lecture, the 1871 private printing *Sokrates und die
  griechische Tragödie*, and *Idyllen aus Messina*), and 6 later post-collapse
  publications (1893–1908, of which only *Ecce Homo* is strictly posthumous
  within this encoding).  Excluded from `Nietzsche.Corpus`:
  *Dionysos-Dithyramben*, occasional short periodical pieces and book reviews,
  correspondence, unreleased lectures printed after 1908, translations, and the
  *Nachlass* notebooks (*Nachlass* 1887 `9[35]` is cited in
  `Philosophy.Nihilism` and remains outside `Nietzsche.Corpus`).  Individual
  titles, dates, and encoding notes (such as imprint vs. composition years) are
  documented in `Nietzsche/Corpus.lean`.
- **Lifecycle (`Nietzsche/Lifecycle.lean`):** Encoded life dates (born 15
  October 1844; Basel appointment February 1869; resigned 1879; collapsed
  January 1889; died 25 August 1900) and completed-age arithmetic
  (`age_at_basel = 24`, `age_at_collapse = 44`, `age_at_death = 55`).
- **Phases (`Nietzsche/Phases.lean`):** Conventional three-period split
  (`principalWorks` partitions 2/2/5; `worksPublished1872to1889` partitions
  2/6/5), with boundary-year inequalities (`early_before_middle`,
  `middle_before_mature`).
- **Theses, Structure, and Passages:** `Theses.lean` checks interpretive
  first-appearance tags across the 26 encoded works for 13 theses;
  `Structure.lean` pins standard section/part/aphorism counts (including
  *Human, All Too Human* Vol. I: 638, *The Gay Science* 1887 ed.: 383, and
  *Beyond Good and Evil*: 296 — total 1,317); `Aphorisms.lean` stores 6
  canonical passages (with abridged/paraphrased German wording in *The Gay
  Science* §341) and proves their stored work titles appear in
  `allPublishedWorks` (`passages_all_attested`).

## 3. Layout

```
lean-toolchain              Lean 4.36.0 (pinned)
lakefile.toml               library target `Nietzsche`, zero dependencies
Nietzsche.lean              root module
Nietzsche/
  Philosophy.lean           philosophy layer aggregator
  Philosophy/
    Genealogy.lean
    Perspectivism.lean
    WillToPower.lean
    EternalRecurrence.lean
    Nihilism.lean
    Aesthetics.lean
  Basic.lean                core types and list utilities
  Corpus.lean               26 encoded works and major-book part lists
  Lifecycle.lean            life dates and age arithmetic
  Chronology.lean           ordering, distinctness, spans, and gaps
  Phases.lean               three-period partition and boundary inequalities
  Theses.lean               interpretive thesis tags and ordering
  Structure.lean            section, part, and aphorism counts
  Aphorisms.lean            6 canonical passages and title attestation
  Concepts.lean             14 doctrines + bridges to Genealogy / Aesthetics
  Arguments.lean            7-cycle & mixed-life instantiations + Man preorder
```

## 4. What Is Proved — and What Is Not

- **Proved:** 63 structural philosophy theorems and 6 source-title checks in
  `Nietzsche.Philosophy.*`, 21 theorems in `Concepts.lean` and `Arguments.lean`
  (doctrine lookups, concrete instantiations, and bridges), and 92
  internal-consistency theorems over the encoded 26-work corpus (ordering,
  distinctness, gaps, phase partitions, tag/title attestations, and life-date
  arithmetic).
- **Not proved:** Empirical historical truth or exhaustive exegesis.
  Bibliographic entries are encoded *data*, and the philosophy modules are
  explicit formal reconstructions of Nietzsche's arguments.

## 5. Building and Checking

```bash
lake build                                                             # build all 38 jobs
rm -rf .lake && lake build                                             # clean rebuild
lake env leanchecker Nietzsche                                         # kernel-check compiled .olean
grep -rn -E '\bsorry\b|\badmit\b|\baxiom\b' Nietzsche.lean Nietzsche/  # must print nothing
```

Once Lean 4.36.0 is installed, builds work offline with no external packages to
download.
