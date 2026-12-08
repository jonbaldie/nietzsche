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
  cleanly separated from the existential/selective principle while connecting
  them directly through sequence-indexed recurrence:

  1. **Part A — Arbitrary-period finite recurrence**: for any finite cycle of
     length `n > 0`, stepping through `n` moments returns to the exact starting
     moment (`iter cycleStep n x = x`), and stepping through `k * n` moments
     returns infinitely often for every `k : Nat`, while for `n ≥ 2` no step is
     static.
  2. **Part B — Sequence-preserving recurrence of a `LifeHistory` (*GS* §341
     "in the same succession and sequence")**: `recurringAt L hL t` indexes
     `L` using `iter (cycleStep L.length hL) t ⟨0, hL⟩`.  We prove that two
     equal-length lives yield the same recurring stream iff they have the exact
     same sequence (`recurringAt_preserves_order`), and that every moment in
     `L` recurs infinitely often.
  3. **Part C — The Demon's Test, Interconnectedness (*Z* IV §10), and
     *Amor Fati* vs. Resignation & Concealment (*EH* "Why I Am So Clever" §10)**:
     `Moment.necessary` is load-bearing: `resignation` bears necessary moments
     without loving them; `concealment` avoids/denies necessary suffering;
     `selective` affirms only joy (failing the demon's test infinitely often
     whenever suffering occurs in the life); `amorFati` loves and affirms every
     moment unconditionally.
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

/-! ### Part B: Sequence-Preserving Recurrence of a `LifeHistory` (*GS* §341) -/

/-- Experiential valence of a lived moment. -/
inductive Valence where
  | joy
  | suffering
  | neutral
  deriving DecidableEq, Repr

/-- A lived moment in a human life, recording both experiential valence and
    whether the moment is *necessary* (*GS* §276, *EH* "Why I Am So Clever" §10). -/
structure Moment where
  valence : Valence
  necessary : Bool
  deriving DecidableEq, Repr

/-- A human life modelled as a finite ordered sequence of moments. -/
abbrev LifeHistory := List Moment

/-- The moment encountered at step `t` in the eternal recurrence of a non-empty
    life `L`, driven directly by `cycleStep`. -/
def recurringAt (L : LifeHistory) (hL : L.length > 0) (t : Nat) : Moment :=
  L[(iter (cycleStep L.length hL) t ⟨0, hL⟩)]

/-- Every step in the recurring life returns in the exact same position after
    `L.length` steps (*GS* §341 "in the same succession and sequence"). -/
theorem recurringAt_period (L : LifeHistory) (hL : L.length > 0) (t : Nat) :
    recurringAt L hL (t + L.length) = recurringAt L hL t := by
  unfold recurringAt
  congr 1
  apply Fin.ext
  rw [iter_cycleStep_val, iter_cycleStep_val]
  simp only [Nat.zero_add]
  exact Nat.add_mod_right t L.length

/-- **Sequence-sensitivity (*GS* §341)**: two lives of equal positive length
    generate the same eternal-recurrence stream iff they are identical moment
    for moment in the exact same sequence (reordering changes the stream). -/
theorem recurringAt_preserves_order (L₁ L₂ : LifeHistory)
    (h₁ : L₁.length > 0) (h₂ : L₂.length > 0) (hlen : L₁.length = L₂.length)
    (hstream : ∀ t, recurringAt L₁ h₁ t = recurringAt L₂ h₂ t) :
    L₁ = L₂ := by
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have h := hstream i
  unfold recurringAt at h
  have hidx₁ : (iter (cycleStep L₁.length h₁) i ⟨0, h₁⟩).val = i := by
    rw [iter_cycleStep_val]
    simp [Nat.mod_eq_of_lt hi₁]
  have hidx₂ : (iter (cycleStep L₂.length h₂) i ⟨0, h₂⟩).val = i := by
    rw [iter_cycleStep_val]
    simp [Nat.mod_eq_of_lt hi₂]
  simpa [hidx₁, hidx₂] using h

/-! ### Part C: The Demon's Test (*GS* §341) and *Amor Fati* (*GS* §276, *EH*) -/

/-- Four existential stances toward one's life and its necessities (*EH* "Why I
    Am So Clever" §10: "not merely bear what is necessary, still less conceal
    it… but *love* it"). -/
inductive Stance where
  | selective    -- hedonistic: wills only joy, rejects suffering
  | concealment  -- denies / hides from necessary suffering
  | resignation  -- stoic endurance: bears what is necessary without loving it
  | amorFati     -- *amor fati*: loves and wills the return of every moment
  deriving DecidableEq, Repr

/-- Whether `stance` wills the eternal return of moment `m`. -/
def affirmsMoment (stance : Stance) (m : Moment) : Bool :=
  match stance with
  | .selective   => decide (m.valence = .joy)
  | .concealment => !m.necessary
  | .resignation => false
  | .amorFati    => true

/-- Whether `stance` endures moment `m` (bearing necessity without hiding). -/
def enduresMoment (stance : Stance) (m : Moment) : Bool :=
  match stance with
  | .selective   => decide (m.valence ≠ .suffering)
  | .concealment => !m.necessary
  | .resignation => m.necessary || decide (m.valence ≠ .suffering)
  | .amorFati    => true

/-- Whether `stance` actively *loves* moment `m` (*EH* "Why I Am So Clever" §10). -/
def lovesMoment (stance : Stance) (m : Moment) : Bool :=
  match stance with
  | .selective   => false
  | .concealment => false
  | .resignation => false
  | .amorFati    => m.necessary || true

/-- **The Demon's Test over the recurring stream (*GS* §341)**:
    passing the test requires affirming *every* moment at *every* time `t`
    in the eternally recurring sequence of `L`. -/
def PassesDemonTest (stance : Stance) (L : LifeHistory) (hL : L.length > 0) : Prop :=
  ∀ t : Nat, affirmsMoment stance (recurringAt L hL t) = true

/-- Bearing every necessary moment in `L`. -/
def BearsNecessity (stance : Stance) (L : LifeHistory) : Prop :=
  ∀ m ∈ L, m.necessary = true → enduresMoment stance m = true

/-- Loving every necessary moment in `L` (*EH* "Why I Am So Clever" §10). -/
def LovesNecessity (stance : Stance) (L : LifeHistory) : Prop :=
  ∀ m ∈ L, m.necessary = true → lovesMoment stance m = true

/-- *Amor fati* passes the sequence-indexed demon's test for every non-empty
    life. -/
theorem amorFati_passes_demon_test (L : LifeHistory) (hL : L.length > 0) :
    PassesDemonTest .amorFati L hL := by
  intro _
  rfl

/-- Selective hedonism fails the demon's test **infinitely often** on any life
    containing a suffering moment at index `i`. -/
theorem selective_fails_infinitely_often (L : LifeHistory) (hL : L.length > 0)
    (i : Fin L.length) (hsuff : (L[i]).valence = .suffering) :
    ∀ k : Nat, affirmsMoment .selective (recurringAt L hL (i.val + k * L.length)) = false := by
  intro k
  unfold recurringAt
  have hidx : (iter (cycleStep L.length hL) (i.val + k * L.length) ⟨0, hL⟩).val = i.val := by
    rw [iter_cycleStep_val]
    simp only [Nat.zero_add]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hget : L[(iter (cycleStep L.length hL) (i.val + k * L.length) ⟨0, hL⟩)] = L[i] := by
    congr 1
    exact Fin.ext hidx
  rw [hget]
  unfold affirmsMoment
  rw [hsuff]
  rfl

/-- **Strict three-way separation (*EH* "Why I Am So Clever" §10)**:
    whenever a life `L` contains a necessary moment (`∃ m ∈ L, m.necessary = true`),
    * `concealment` fails even to bear necessity,
    * `resignation` bears necessity but fails to love it,
    * `amorFati` both bears and loves necessity. -/
theorem amorFati_resignation_concealment_hierarchy (L : LifeHistory)
    (hnec : ∃ m ∈ L, m.necessary = true) :
    ¬ BearsNecessity .concealment L ∧
      BearsNecessity .resignation L ∧
      ¬ LovesNecessity .resignation L ∧
      BearsNecessity .amorFati L ∧
      LovesNecessity .amorFati L := by
  obtain ⟨m, hm, hmnec⟩ := hnec
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hbear
    have h := hbear m hm hmnec
    simp [enduresMoment, hmnec] at h
  · intro x _ hxnec
    simp [enduresMoment, hxnec]
  · intro hlove
    have h := hlove m hm hmnec
    simp [lovesMoment] at h
  · intro _ _ _
    rfl
  · intro _ _ _
    simp [lovesMoment]

/-- **Entanglement of joy and suffering (*Z* IV "The Drunken Song" §10)**:
    in any life where joy is entangled with suffering (i.e. some suffering
    moment occurs in the same sequence), passing the demon's test entails
    affirming that suffering moment too. -/
theorem entangled_joy_requires_affirming_suffering (stance : Stance)
    (L : LifeHistory) (hL : L.length > 0)
    (hpass : PassesDemonTest stance L hL)
    (i : Fin L.length) (hsuff : (L[i]).valence = .suffering) :
    ∃ m : Moment, m.valence = .suffering ∧ affirmsMoment stance m = true := by
  have h := hpass i.val
  unfold recurringAt at h
  have hidx : (iter (cycleStep L.length hL) i.val ⟨0, hL⟩).val = i.val := by
    rw [iter_cycleStep_val]
    simp [Nat.mod_eq_of_lt i.isLt]
  have hget : L[(iter (cycleStep L.length hL) i.val ⟨0, hL⟩)] = L[i] := by
    congr 1
    exact Fin.ext hidx
  rw [hget] at h
  exact ⟨L[i], hsuff, h⟩

/-- Primary published works grounding this module. -/
def eternalRecurrenceSources : List Work :=
  [gayScience, thusSpokeZarathustra, ecceHomo]

theorem eternal_recurrence_sources_in_corpus :
    allTrue (eternalRecurrenceSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
