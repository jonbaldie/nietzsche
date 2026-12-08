import Nietzsche.Basic
import Nietzsche.Corpus
import Nietzsche.Philosophy.Genealogy
import Nietzsche.Philosophy.Aesthetics

namespace Nietzsche

set_option autoImplicit false

/-
  Concepts: Nietzsche's philosophical doctrines and value-systems as formal
  objects.  This is a second layer over the bibliographic corpus: it models
  (a) the central doctrines with their periods and first works in the corpus,
  and (b) the two competing value-systems of the *Genealogie* as functions
  over a finite trait ontology, where the slave valuation is exactly the
  "revaluation" (Umwertung) of the master's — the composition of the master
  table with a value-inversion.

  The trait model is deliberately small and toy-like: it formalises the
  *shape* of the two valuations (Genealogy I), not Nietzsche's entire
  psychology.  Doctrines and periods are interpretive (README §9).

  Note on first works: `doctrineFirstWork` records the first prominent
  presentation in the corpus, agreeing with the thesis-first-appearance
  mapping in `Theses` (e.g. master/slave morality and ressentiment are
  introduced in *Beyond Good and Evil* §§195/260; the *Genealogie*
  develops them).
-/

/-- The central doctrines, as first-articulated in the corpus. -/
inductive Doctrine where
  | apollonian
  | dionysian
  | socraticOptimism
  | slaveMorality
  | masterMorality
  | ressentiment
  | willToPower
  | eternalRecurrence
  | amorFati
  | ubermensch
  | perspectivism
  | godIsDead
  | herdMorality
  | genealogy
  deriving DecidableEq, Repr

/-- Every doctrine with the work in which the corpus first presents it.
    Interpretive: later systematic statements complicate each entry. -/
def doctrineFirstWork : Doctrine → Work
  | .apollonian => birthOfTragedy
  | .dionysian => birthOfTragedy
  | .socraticOptimism => birthOfTragedy
  | .slaveMorality => beyondGoodAndEvil
  | .masterMorality => beyondGoodAndEvil
  | .ressentiment => beyondGoodAndEvil
  | .willToPower => thusSpokeZarathustra
  | .eternalRecurrence => gayScience
  | .amorFati => gayScience
  | .ubermensch => thusSpokeZarathustra
  | .perspectivism => beyondGoodAndEvil
  | .godIsDead => gayScience
  | .herdMorality => gayScience
  | .genealogy => genealogyOfMorals

/-- The phase to which each doctrine is canonically assigned. -/
def doctrinePhase : Doctrine → Phase
  | .apollonian => .early
  | .dionysian => .early
  | .socraticOptimism => .early
  | .slaveMorality => .mature
  | .masterMorality => .mature
  | .ressentiment => .mature
  | .willToPower => .mature
  | .eternalRecurrence => .middle
  | .amorFati => .middle
  | .ubermensch => .mature
  | .perspectivism => .mature
  | .godIsDead => .middle
  | .herdMorality => .middle
  | .genealogy => .mature

/-- All fourteen doctrines, in canonical order. -/
def allDoctrines : List Doctrine :=
  [.apollonian, .dionysian, .socraticOptimism, .slaveMorality,
    .masterMorality, .ressentiment, .willToPower, .eternalRecurrence,
    .amorFati, .ubermensch, .perspectivism, .godIsDead, .herdMorality,
    .genealogy]

/-- The two artistic drives of *The Birth of Tragedy*. -/
inductive Drive where
  | apollonian
  | dionysian
  deriving DecidableEq, Repr

/-- The tragic artwork is produced by uniting the two drives; either drive
    alone yields dream (Apollonian) or intoxication (Dionysian), not
    tragedy. -/
def tragicUnion : Drive → Drive → Bool
  | .apollonian, .dionysian => true
  | .dionysian, .apollonian => true
  | _, _ => false

/-- Valuations used by the two value-systems. -/
inductive Valuation where
  | good
  | bad
  | evil
  deriving DecidableEq, Repr

/-- The finite trait ontology of the *Genealogie* model. -/
inductive Trait where
  | power
  | weakness
  | pride
  | humility
  | strength
  | meekness
  | health
  | sickness
  deriving DecidableEq, Repr

/-- The noble's valuation (Genealogy I): the powerful, proud, strong and
    healthy are good; their opposites are bad. -/
def masterValuation : Trait → Valuation
  | .power => .good
  | .weakness => .bad
  | .pride => .good
  | .humility => .bad
  | .strength => .good
  | .meekness => .bad
  | .health => .good
  | .sickness => .bad

/-- The slave's valuation: a ressentiment-driven revaluation in which the
    powerful are evil and the meek, humble and weak are good. -/
def slaveValuation : Trait → Valuation
  | .power => .evil
  | .weakness => .good
  | .pride => .evil
  | .humility => .good
  | .strength => .evil
  | .meekness => .good
  | .health => .evil
  | .sickness => .good

/-- The revaluation itself: what was good becomes evil, what was bad becomes
    good (from the slave's standpoint). -/
def revalue : Valuation → Valuation
  | .good => .evil
  | .bad => .good
  | .evil => .good

/-- Noble-trait predicate for the concrete 8-trait *GM* I ontology. -/
def isNobleTrait : Trait → Bool
  | .power    => true
  | .weakness => false
  | .pride    => true
  | .humility => false
  | .strength => true
  | .meekness => false
  | .health   => true
  | .sickness => false

/-- Translation between `Valuation` and `Philosophy.MoralValue`. -/
def Valuation.toMoralValue : Valuation → Philosophy.MoralValue
  | .good => .good
  | .bad  => .bad
  | .evil => .evil

/-- The concrete 8-trait `masterValuation` instantiates the polymorphic
    `Philosophy.mkMasterValuation`. -/
theorem masterValuation_instantiates_genealogy (t : Trait) :
    (masterValuation t).toMoralValue = Philosophy.mkMasterValuation isNobleTrait t := by
  cases t <;> rfl

/-- The concrete 8-trait `slaveValuation` instantiates the polymorphic
    `Philosophy.mkSlaveValuation`. -/
theorem slaveValuation_instantiates_genealogy (t : Trait) :
    (slaveValuation t).toMoralValue = Philosophy.mkSlaveValuation isNobleTrait t := by
  cases t <;> rfl

/-- The slave's table is exactly the revaluation of the master's table. -/
theorem slave_is_revaluation (t : Trait) :
    slaveValuation t = revalue (masterValuation t) := by
  cases t <;> rfl

/-- The revaluation flips power from good to evil. -/
theorem revaluation_of_power :
    revalue (masterValuation Trait.power) = Valuation.evil := rfl

/-- The revaluation flips weakness from bad to good. -/
theorem revaluation_of_weakness :
    revalue (masterValuation Trait.weakness) = Valuation.good := rfl

/-- There are exactly fourteen doctrines. -/
theorem all_doctrines_count : allDoctrines.length = 14 := rfl

/-- The two drives do not union with themselves. -/
theorem apollonian_alone_is_not_tragic :
    tragicUnion Drive.apollonian Drive.apollonian = false := rfl

theorem dionysian_alone_is_not_tragic :
    tragicUnion Drive.dionysian Drive.dionysian = false := rfl

/-- The union of the two drives is the tragic. -/
theorem tragedy_from_union :
    tragicUnion Drive.apollonian Drive.dionysian = true := rfl

/-- Bridge to `Philosophy.Aesthetics`: `tragicUnion d₁ d₂` agrees with
    `Philosophy.isAtticTragedy` for the non-Socratic culture formed by `d₁` and `d₂`. -/
theorem tragicUnion_matches_aesthetics (d₁ d₂ : Drive) :
    tragicUnion d₁ d₂ =
      Philosophy.isAtticTragedy
        { apollonian := decide (d₁ = .apollonian ∨ d₂ = .apollonian)
          dionysian := decide (d₁ = .dionysian ∨ d₂ = .dionysian)
          pleasureInDissonance := false
          socraticOptimism := false } := by
  cases d₁ <;> cases d₂ <;> rfl

/-- Every doctrine is assigned to exactly one work. -/
def doctrineWorks : List Work := allDoctrines.map doctrineFirstWork

theorem doctrine_works_count : doctrineWorks.length = 14 := rfl

/-- The early period's canonical doctrines are the three Birth-of-Tragedy
    concepts; the two middle-period signature doctrines (eternal recurrence,
    amor fati) both first appear in *Die fröhliche Wissenschaft*
    (already proved as thesis first-appearances in `Theses`). -/
theorem eternal_recurrence_first_work :
    (doctrineFirstWork Doctrine.eternalRecurrence).germanTitle =
      gayScience.germanTitle := rfl

end Nietzsche
