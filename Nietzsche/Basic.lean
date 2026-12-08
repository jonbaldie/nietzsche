/-
  Core types for the Nietzsche formalisation.

  This module is purely foundational: it defines the small alphabet used
  throughout the project (publication status, period phase, philosophical
  theses, dates, works, sub-works and aphorisms) together with a few generic
  list utilities.  All proofs in the project are kernel checks (`rfl` /
  `decide`) over finite data defined in `Nietzsche.Corpus`.
-/

namespace Nietzsche

/-- How a work's first publication relates to Nietzsche's life events.
    `lifetime`: first published while competent (before January 1889).
    `afterCollapse`: written before the collapse, first published after it
    but before death.  `posthumous`: first published after his death. -/
inductive PublicationStatus where
  | lifetime
  | afterCollapse
  | posthumous
  deriving Repr, DecidableEq

/--
  Conventional periodisation of the career.  Boundaries are scholarly
  convention, not fact.  The classification used here follows the usual
  three-period scheme with cut-points around 1876 and 1882 (see README §5).
  `early`: 1872–1876 (Wagnerian / Schopenhauerian).  `middle`: 1878–1882
  ("free spirit").  `mature`: 1883–1889.
-/
inductive Phase where
  | early
  | middle
  | mature
  deriving Repr, DecidableEq

/--
  Major philosophical theses, as a finite alphabet.

  The mapping from works to theses (see `Nietzsche.Theses`) is interpretive
  and non-exhaustive: it records each thesis's first *prominent* public
  appearance in the published output.  Precursor remarks may exist earlier.
-/
inductive Thesis where
  | apollonianDionysian
  | godIsDead
  | eternalRecurrence
  | amorFati
  | overman
  | willToPower
  | masterSlaveMorality
  | ressentiment
  | christianMoralityCritique
  | herdMorality
  | perspectivism
  | freeSpirit
  | nihilism
  deriving Repr, DecidableEq

/-- A calendar date, year/month/day only (no time, no place). -/
structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, DecidableEq

/--
  A published work in the corpus.  Years are calendar years.
  `composedEnd` is the year composition ended (or was last worked on, for
  unfinished drafts such as *Die Philosophie im tragischen Zeitalter*), so
  for manuscripts published posthumously the gap between `composedEnd` and
  `firstPublished` is visible in the data.
-/
structure Work where
  germanTitle : String
  englishTitle : String
  firstPublished : Nat
  composedEnd : Nat
  status : PublicationStatus
  phase : Phase
  theses : List Thesis
  deriving Repr, DecidableEq

/-- A numbered part of a work (a meditation, a Zarathustra part, a treatise). -/
structure SubWork where
  title : String
  year : Nat
  deriving Repr, DecidableEq

/--
  A famous published passage: the work and section it comes from, the
  German original and an English translation.  German wording follows the
  commonly quoted form; punctuation varies slightly by edition (README §7).
-/
structure Aphorism where
  workGermanTitle : String
  sectionRef : String
  german : String
  english : String
  deriving Repr, DecidableEq

/--
  Completed years of age on date `on` for someone born on `born`.
  The birthday counts as reached in the birth month on or after the birth day.
-/
def ageAt (born on : Date) : Nat :=
  if on.month > born.month ∨ (on.month = born.month ∧ on.day ≥ born.day) then
    on.year - born.year
  else
    on.year - born.year - 1

/-
  Generic list utilities, defined locally so that no external library or
  version-varying core API is needed.  All are simple structural recursions.
-/

/-- Membership test for lists of strings, using decidable equality. -/
def containsString (s : String) : List String → Bool
  | [] => false
  | x :: xs => (if x = s then true else false) || containsString s xs

/-- True iff the list contains no duplicates. -/
def distinctString : List String → Bool
  | [] => true
  | x :: xs => !(containsString x xs) && distinctString xs

/-- Conjunction over a list of booleans. -/
def allTrue : List Bool → Bool
  | [] => true
  | b :: bs => b && allTrue bs

/-- True iff every element of the list is `≥ n`. -/
def allGE (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x ≥ n) && allGE n xs

/-- True iff every element of the list is `≤ n`. -/
def allLE (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x ≤ n) && allLE n xs

/-- True iff every element of the list is `< n`. -/
def allLT (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < n) && allLT n xs

/-- Maximum of a list, 0 if empty. -/
def maxOf : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxOf xs)

/-- First element, if any. -/
def firstOf : List Work → Option Work
  | [] => none
  | w :: _ => some w

/-- Head of an aphorism list, if any. -/
def firstAphorism : List Aphorism → Option Aphorism
  | [] => none
  | a :: _ => some a

/-- Last element of an aphorism list, if any. -/
def lastAphorism : List Aphorism → Option Aphorism
  | [] => none
  | [a] => some a
  | _ :: a :: rest => lastAphorism (a :: rest)

/-- Last element, if any. -/
def lastOf : List Work → Option Work
  | [] => none
  | [w] => some w
  | _ :: w :: rest => lastOf (w :: rest)

/-- Number of works in the list classified with phase `p`. -/
def countPhase (p : Phase) : List Work → Nat
  | [] => 0
  | w :: rest => (if w.phase = p then 1 else 0) + countPhase p rest

end Nietzsche
