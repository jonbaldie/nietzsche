import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Eternal Recurrence and *Amor Fati*

  Formalises both facets of Nietzsche's thought of eternal recurrence and
  *amor fati* (*The Gay Science* §§276, 341; *Thus Spoke Zarathustra* III
  "On the Vision and the Riddle", IV "The Drunken Song" §10; *Ecce Homo*
  "Why I Am So Clever" §10), keeping the mathematical/periodic structure
  cleanly separated from the existential/selective principle:

  1. **Part A — Arbitrary-period finite recurrence**: for any finite cycle of
     length `n > 0`, stepping through `n` moments returns to the exact starting
     moment (`iter step n x = x`), and stepping through `k * n` moments returns
     infinitely often for every `k : Nat`, while for `n ≥ 2` no step is static.
  2. **Part B — Existential selection (*das größte Schwergewicht*) and
     *amor fati***: the demon of *GS* §341 demands willing *every* moment of
     one's life back without subtraction ("every pain and every joy").  We
     distinguish three stances (`selective`, `resignation`, `amorFati`) and
     prove:
     * `amorFati` passes the demon's test for any life;
     * `selective` preference (affirming only joy) fails the demon's test on
       any life containing suffering;
     * `resignation` (enduring necessity without loving it) is strictly weaker
       than `amorFati` on every non-empty life (*EH* "Why I Am So Clever" §10).
-/

/-! ### Part A: Arbitrary-Period Finite Recurrence -/

/-- Iterate an endofunction `k` times. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

/-- One cyclic step in a finite life-cycle of arbitrary length `n > 0`. -/
def cycleStep (n : Nat) (hn : n > 0) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Auxiliary invariant: `k` steps advance the index by `k` modulo `n`. -/
theorem iter_cycleStep_val (n : Nat) (hn : n > 0) (k : Nat) (x : Fin n) :
    (iter (cycleStep n hn) k x).val = (x.val + k) % n := by
  induction k generalizing x with
  | zero =>
      simp [iter, Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
      simp only [iter]
      rw [ih (cycleStep n hn x)]
      unfold cycleStep
      simp only
      have h : ((x.val + 1) % n + k) % n = (x.val + (k + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        omega
      exact h

/-- **Periodicity theorem**: for every `n > 0` and every moment `x : Fin n`,
    exactly `n` steps return to `x`. -/
theorem recurrence_after_period (n : Nat) (hn : n > 0) (x : Fin n) :
    iter (cycleStep n hn) n x = x := by
  apply Fin.ext
  rw [iter_cycleStep_val]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- **Infinite return**: for any repetition count `k : Nat`, `k * n` steps
    return to the exact same moment `x`. -/
theorem recurrence_infinitely_often (n : Nat) (hn : n > 0) (k : Nat) (x : Fin n) :
    iter (cycleStep n hn) (k * n) x = x := by
  apply Fin.ext
  rw [iter_cycleStep_val]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

/-- For any non-trivial cycle (`n ≥ 2`), each step genuinely advances:
    recurrence is dynamic return, never stasis. -/
theorem cycleStep_ne_self (n : Nat) (hn : n ≥ 2) (x : Fin n) :
    cycleStep n (by omega) x ≠ x := by
  intro heq
  have hval : (x.val + 1) % n = x.val := congrArg Fin.val heq
  have hlt : x.val < n := x.isLt
  by_cases hlast : x.val + 1 = n
  · rw [hlast, Nat.mod_self] at hval
    omega
  · have hlt2 : x.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt2] at hval
    omega

/-! ### Part B: The Demon's Test (*GS* §341) and *Amor Fati* (*GS* §276, *EH*) -/

/-- Experiential valence of a lived moment. -/
inductive Valence where
  | joy
  | suffering
  | neutral
  deriving DecidableEq, Repr

/-- A lived moment in a human life. -/
structure Moment where
  valence : Valence
  necessary : Bool
  deriving DecidableEq, Repr

/-- A human life modelled as a finite sequence of moments. -/
abbrev LifeHistory := List Moment

/-- Three existential stances toward one's life. -/
inductive Stance where
  | selective    -- hedonistic: wills only joy, rejects suffering
  | resignation  -- stoic endurance: bears necessity without loving it
  | amorFati     -- *amor fati*: loves and wills the return of every moment
  deriving DecidableEq, Repr

/-- Whether `stance` wills the eternal return of moment `m`. -/
def affirmsMoment (stance : Stance) (m : Moment) : Bool :=
  match stance with
  | .selective   => decide (m.valence = .joy)
  | .resignation => false
  | .amorFati    => true

/-- Whether `stance` endures moment `m`. -/
def enduresMoment (stance : Stance) (m : Moment) : Bool :=
  match stance with
  | .selective   => decide (m.valence ≠ .suffering)
  | .resignation => true
  | .amorFati    => true

/-- Whether `stance` actively *loves* moment `m` (*EH* "Why I Am So Clever" §10). -/
def lovesMoment (stance : Stance) (_m : Moment) : Bool :=
  match stance with
  | .selective   => false
  | .resignation => false
  | .amorFati    => true

/-- **The Demon's Test (*GS* §341, *Z* IV "The Drunken Song" §10)**:
    passing the test requires affirming *every* moment of the life without
    exception — no cherry-picking of joy without suffering. -/
def PassesDemonTest (stance : Stance) (L : LifeHistory) : Prop :=
  ∀ m ∈ L, affirmsMoment stance m = true

/-- Loving every moment of a life (*amor fati*). -/
def LovesAll (stance : Stance) (L : LifeHistory) : Prop :=
  ∀ m ∈ L, lovesMoment stance m = true

/-- Enduring every moment of a life. -/
def EnduresAll (stance : Stance) (L : LifeHistory) : Prop :=
  ∀ m ∈ L, enduresMoment stance m = true

/-- *Amor fati* passes the demon's test for every life, regardless of its
    suffering moments. -/
theorem amorFati_passes_demon_test (L : LifeHistory) :
    PassesDemonTest .amorFati L := by
  intro _ _
  rfl

/-- Selective hedonism fails the demon's test on any life that contains even
    a single moment of suffering. -/
theorem selective_fails_with_suffering (L : LifeHistory)
    (hsuff : ∃ m ∈ L, m.valence = .suffering) :
    ¬ PassesDemonTest .selective L := by
  intro hpass
  obtain ⟨m, hmem, hval⟩ := hsuff
  have haff := hpass m hmem
  unfold affirmsMoment at haff
  rw [hval] at haff
  contradiction

/-- Any stance that passes the demon's test on a life containing suffering
    must affirm suffering too (*Z* IV "The Drunken Song" §10). -/
theorem demon_test_requires_affirming_suffering (stance : Stance) (L : LifeHistory)
    (hpass : PassesDemonTest stance L) (m : Moment) (hmem : m ∈ L) :
    affirmsMoment stance m = true :=
  hpass m hmem

/-- **Strict separation of *amor fati* from resignation** (*EH* "Why I Am So
    Clever" §10: "not merely bear what is necessary… but *love* it"):
    for any non-empty life, both `resignation` and `amorFati` endure every
    moment, `amorFati` loves every moment, and `resignation` fails `LovesAll`. -/
theorem amorFati_strictly_stronger_than_resignation (L : LifeHistory) (hne : L ≠ []) :
    EnduresAll .resignation L ∧
      EnduresAll .amorFati L ∧
      LovesAll .amorFati L ∧
      ¬ LovesAll .resignation L := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro hloves
  cases L with
  | nil => exact hne rfl
  | cons m _ =>
      have hm := hloves m (List.mem_cons_self ..)
      contradiction

/-- Primary published works grounding this module. -/
def eternalRecurrenceSources : List Work :=
  [gayScience, thusSpokeZarathustra, ecceHomo]

theorem eternal_recurrence_sources_in_corpus :
    allTrue (eternalRecurrenceSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
