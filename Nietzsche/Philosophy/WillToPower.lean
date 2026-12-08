import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Will to Power, Drive-Hierarchy (*Rangordnung*), Sublimation, and Decadence

  Formalises structural aspects of Nietzsche's drive psychology and theory of
  power (*Beyond Good and Evil* §§12, 13, 19, 36; *Thus Spoke Zarathustra* II
  "On Self-Overcoming"; *Twilight of the Idols* "Morality as Anti-Nature"
  §§1, 3; *The Case of Wagner* §7):

  1. **The soul as a social structure of drives** (*BGE* §§12, 19): an agent
     is modelled as a list of drives, each with vitality `strength`, a
     `channel` (`raw`, `sublimated`, or `extirpated`), and `alignedWithWhole`.
     An extirpated drive has `effectiveStrength = 0`, cannot be revived by
     sublimation, and cannot block a living drive from commanding.
  2. **Rank-order (*Rangordnung*) vs. Decadence (*CW* §7)**: a drive-system is
     `WellOrdered` when there is a *living* commanding drive at a unique index
     `i` (`effectiveStrength > 0`) whose effective strength strictly exceeds
     every other index `j ≠ i`, AND all living drives are aligned with the
     organic whole.
  3. **Sublimation (*Sublimierung*) vs. Extirpation (*Ausrottung*)**
     (*TI* "Morality as Anti-Nature" §§1, 3): extirpating a living passion
     strictly destroys vitality, whereas spiritualising/sublimating a living
     drive preserves vitality while redirecting its channel.
  4. **Iterated Self-Overcoming (*Selbstüberwindung*)** (*Z* II, *BGE* §13):
     `overcomeAll` folds a sequence of resistances into power, strictly
     increases power whenever any positive resistance is overcome, and grows
     unboundedly under iterated unit resistances.
-/

/-- The channel through which a drive expresses its energy. -/
inductive DriveChannel where
  | raw         -- unchannelled instinctual impulse
  | sublimated  -- spiritualised / creatively redirected (*Sublimierung*)
  | extirpated  -- suppressed / castrated (*Ausrottung*)
  deriving DecidableEq, Repr

/-- A single drive in the psyche's social structure (*BGE* §12, *CW* §7). -/
structure DriveState where
  name : String
  strength : Nat
  channel : DriveChannel
  alignedWithWhole : Bool := true
  deriving DecidableEq, Repr

/-- Effective vitality of a drive: an extirpated drive contributes `0`
    regardless of its historical `strength` field. -/
def DriveState.effectiveStrength (d : DriveState) : Nat :=
  match d.channel with
  | .extirpated => 0
  | .raw        => d.strength
  | .sublimated => d.strength

/-- Whether a drive is alive (positive effective strength, hence non-extirpated). -/
def DriveState.isAlive (d : DriveState) : Prop :=
  d.effectiveStrength > 0

/-- Total effective vitality of a system of drives. -/
def totalVitality : List DriveState → Nat
  | [] => 0
  | d :: ds => d.effectiveStrength + totalVitality ds

/-- **Sublimation (*Sublimierung*, *TI* "Morality as Anti-Nature" §§1, 3)**:
    redirect matching *non-extirpated* drives into the `sublimated` channel
    aligned with the whole, without destroying their strength.  An already
    extirpated drive cannot be resurrected by sublimation. -/
def sublimate (p : DriveState → Bool) : List DriveState → List DriveState
  | [] => []
  | d :: ds =>
      (if p d && decide (d.channel ≠ .extirpated) then
         { d with channel := .sublimated, alignedWithWhole := true }
       else d) :: sublimate p ds

/-- **Extirpation (*Ausrottung*, *TI* "Morality as Anti-Nature" §1)**:
    castrate matching drives by setting their channel to `.extirpated` and
    zeroing their strength. -/
def extirpate (p : DriveState → Bool) : List DriveState → List DriveState
  | [] => []
  | d :: ds =>
      (if p d then { d with strength := 0, channel := .extirpated } else d) ::
        extirpate p ds

/-- Sublimation cannot resurrect an extirpated drive. -/
theorem sublimate_cannot_revive_extirpated (p : DriveState → Bool) (d : DriveState)
    (hext : d.channel = .extirpated) :
    sublimate p [d] = [d] := by
  simp [sublimate, hext]

/-- Under this energy-conserving model of spiritualisation, sublimation
    preserves total effective vitality for any drive-system. -/
theorem sublimate_preserves_vitality (p : DriveState → Bool) (ds : List DriveState) :
    totalVitality (sublimate p ds) = totalVitality ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      unfold sublimate totalVitality
      cases hc : d.channel <;> cases hp : p d <;>
        simp [DriveState.effectiveStrength, hc, ih]

/-- Extirpation never increases total vitality. -/
theorem extirpate_le_vitality (p : DriveState → Bool) (ds : List DriveState) :
    totalVitality (extirpate p ds) ≤ totalVitality ds := by
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons d rest ih =>
      unfold extirpate totalVitality
      cases p d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.add_le_add_left ih d.effectiveStrength
      · simp only [↓reduceIte, DriveState.effectiveStrength, Nat.zero_add]
        exact Nat.le_trans ih (Nat.le_add_left (totalVitality rest) d.effectiveStrength)

/-- **Extirpation strictly diminishes vitality** whenever at least one
    targeted living drive (`effectiveStrength > 0`) is extirpated
    (*TI* "Morality as Anti-Nature" §1). -/
theorem extirpate_strictly_reduces_vitality (p : DriveState → Bool) (ds : List DriveState)
    (h : ∃ d ∈ ds, p d = true ∧ d.isAlive) :
    totalVitality (extirpate p ds) < totalVitality ds := by
  induction ds with
  | nil =>
      obtain ⟨_, hmem, _⟩ := h
      cases hmem
  | cons d rest ih =>
      obtain ⟨x, hxmem, hpx, hpos⟩ := h
      cases hxmem with
      | head =>
          unfold extirpate totalVitality
          rw [hpx]
          simp only [↓reduceIte]
          have h0 : ({ d with strength := 0, channel := .extirpated } : DriveState).effectiveStrength = 0 := rfl
          rw [h0, Nat.zero_add]
          have hle := extirpate_le_vitality p rest
          unfold DriveState.isAlive at hpos
          omega
      | tail _ hmemRest =>
          have hsub := ih ⟨x, hmemRest, hpx, hpos⟩
          unfold extirpate totalVitality
          cases p d
          · simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [↓reduceIte, DriveState.effectiveStrength, Nat.zero_add]
            omega

/-- **Sublimation strictly preserves more vitality than extirpation** whenever
    any targeted passion is alive (`effectiveStrength > 0`). -/
theorem sublimate_dominates_extirpate (p : DriveState → Bool) (ds : List DriveState)
    (h : ∃ d ∈ ds, p d = true ∧ d.isAlive) :
    totalVitality (extirpate p ds) < totalVitality (sublimate p ds) := by
  rw [sublimate_preserves_vitality]
  exact extirpate_strictly_reduces_vitality p ds h

/-! ### Rank-Order (*Rangordnung*) and Decadence (*CW* §7) -/

/-- Index `i` is the commanding drive of `ds` iff:
    1. `ds[i]` is alive (`effectiveStrength > 0`),
    2. `ds[i]` strictly exceeds every *other* index `j ≠ i` in effective strength,
    3. every living drive in `ds` is aligned with the organic whole (*CW* §7). -/
def IsCommanderAt (ds : List DriveState) (i : Fin ds.length) : Prop :=
  (ds[i]).isAlive ∧
    (∀ j : Fin ds.length, j ≠ i → (ds[j]).effectiveStrength < (ds[i]).effectiveStrength) ∧
    (∀ j : Fin ds.length, (ds[j]).isAlive → (ds[j]).alignedWithWhole = true)

/-- A drive-system is well-ordered (*Rangordnung*) when it has a living
    commanding drive organising an aligned whole. -/
def WellOrdered (ds : List DriveState) : Prop :=
  ∃ i : Fin ds.length, IsCommanderAt ds i

/-- Decadence (*CW* §7): lack of an organising living hierarchy — either no
    unique living commander exists or autonomous parts gain vitality at the
    expense of the whole. -/
def DecadentAnarchy (ds : List DriveState) : Prop :=
  ¬ WellOrdered ds

/-- An extirpated drive (even with non-zero historical `strength`) cannot block
    a living, aligned drive from commanding. -/
theorem extirpated_cannot_block_living_commander (live dead : DriveState)
    (hlive : live.isAlive) (haligned : live.alignedWithWhole = true)
    (hdead : dead.channel = .extirpated) :
    WellOrdered [live, dead] := by
  refine ⟨⟨0, by simp⟩, hlive, ?_, ?_⟩
  · intro j hne
    match j with
    | ⟨0, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩ =>
        have h0 : dead.effectiveStrength = 0 := by simp [DriveState.effectiveStrength, hdead]
        show dead.effectiveStrength < live.effectiveStrength
        rw [h0]
        exact hlive
    | ⟨n + 2, h⟩ => simp at h; omega
  · intro j hj
    match j with
    | ⟨0, _⟩ => exact haligned
    | ⟨1, _⟩ =>
        simp [DriveState.isAlive, DriveState.effectiveStrength, hdead] at hj
    | ⟨n + 2, h⟩ => simp at h; omega

/-- **Uniqueness of the commanding index**: a well-ordered psyche has at most
    one commanding drive index. -/
theorem commander_index_unique {ds : List DriveState} {i₁ i₂ : Fin ds.length}
    (h₁ : IsCommanderAt ds i₁) (h₂ : IsCommanderAt ds i₂) : i₁ = i₂ := by
  by_cases heq : i₁ = i₂
  · exact heq
  · have hlt₁ : (ds[i₂]).effectiveStrength < (ds[i₁]).effectiveStrength :=
      h₁.2.1 i₂ (Ne.symm heq)
    have hlt₂ : (ds[i₁]).effectiveStrength < (ds[i₂]).effectiveStrength :=
      h₂.2.1 i₁ heq
    omega

/-- **Tied maximum drives yield decadence** for *any* drive-system `ds`
    containing two distinct indices `i ≠ j` whose effective strength is maximal. -/
theorem tied_max_drives_not_wellOrdered {ds : List DriveState}
    (i j : Fin ds.length) (hne : i ≠ j)
    (heq : (ds[i]).effectiveStrength = (ds[j]).effectiveStrength)
    (hmax : ∀ k : Fin ds.length, (ds[k]).effectiveStrength ≤ (ds[i]).effectiveStrength) :
    DecadentAnarchy ds := by
  intro ⟨c, _, hdom, _⟩
  by_cases hci : c = i
  · subst hci
    have hlt := hdom j (Ne.symm hne)
    omega
  · have hlt := hdom i (Ne.symm hci)
    have hle := hmax c
    omega

/-- Two identical entries `[d, d]` (even zero-strength or extirpated) can never
    be `WellOrdered`. -/
theorem duplicate_drives_not_wellOrdered (d : DriveState) :
    DecadentAnarchy [d, d] := by
  apply tied_max_drives_not_wellOrdered ⟨0, by simp⟩ ⟨1, by simp⟩
  · intro h
    cases h
  · rfl
  · intro k
    match k with
    | ⟨0, _⟩ => exact Nat.le_refl d.effectiveStrength
    | ⟨1, _⟩ => exact Nat.le_refl d.effectiveStrength
    | ⟨n + 2, h⟩ => simp at h; omega

/-- **Part-vs-whole decadence (*CW* §7)**: if any living part defects from the
    whole (`alignedWithWhole = false`), the system is decadent even if one
    drive is stronger than all others. -/
theorem autonomous_parts_are_decadent {ds : List DriveState}
    (j : Fin ds.length) (halive : (ds[j]).isAlive)
    (hdefect : (ds[j]).alignedWithWhole = false) :
    DecadentAnarchy ds := by
  intro ⟨_, _, _, haligned⟩
  have htrue := haligned j halive
  rw [hdefect] at htrue
  contradiction

/-! ### Iterated Self-Overcoming (*Selbstüberwindung*, *Z* II, *BGE* §13) -/

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | r :: rs => r + sumNat rs

/-- Overcoming a resistance `r` adds that overcome resistance to power. -/
def overcome (power resistance : Nat) : Nat :=
  power + resistance

/-- Iterated self-overcoming across a sequence of resistances. -/
def overcomeAll (power : Nat) : List Nat → Nat
  | [] => power
  | r :: rs => overcomeAll (overcome power r) rs

/-- Iterated self-overcoming equals initial power plus the sum of all overcome
    resistances. -/
theorem overcomeAll_eq_add_sum (power : Nat) (rs : List Nat) :
    overcomeAll power rs = power + sumNat rs := by
  induction rs generalizing power with
  | nil => simp [overcomeAll, sumNat]
  | cons r rest ih =>
      simp only [overcomeAll, sumNat, overcome]
      rw [ih (power + r)]
      omega

/-- Iterated overcoming never decreases power. -/
theorem overcomeAll_ge (power : Nat) (rs : List Nat) :
    power ≤ overcomeAll power rs := by
  rw [overcomeAll_eq_add_sum]
  omega

/-- Overcoming at least one positive resistance in a sequence strictly
    increases power, unlike static self-preservation (`resistance = 0`, *BGE* §13). -/
theorem overcomeAll_strictly_increases (power : Nat) (rs : List Nat)
    (hpos : ∃ r ∈ rs, r > 0) :
    power < overcomeAll power rs := by
  rw [overcomeAll_eq_add_sum]
  have hsum : sumNat rs > 0 := by
    induction rs with
    | nil =>
        obtain ⟨_, hmem, _⟩ := hpos
        cases hmem
    | cons r rest ih =>
        obtain ⟨x, hxmem, hxpos⟩ := hpos
        cases hxmem with
        | head =>
            unfold sumNat
            exact Nat.lt_of_lt_of_le hxpos (Nat.le_add_right r (sumNat rest))
        | tail _ hrest =>
            have h := ih ⟨x, hrest, hxpos⟩
            unfold sumNat
            exact Nat.lt_of_lt_of_le h (Nat.le_add_left (sumNat rest) r)
  exact Nat.lt_add_of_pos_right hsum

/-- Sum of `n` unit resistances is `n`. -/
theorem sumNat_replicate_one (n : Nat) :
    sumNat (List.replicate n 1) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [List.replicate, sumNat, ih]
      omega

/-- **Unbounded iterated self-overcoming**: starting from any `power` and any
    `bound`, iterating unit resistance-overcoming `bound + 1` times surpasses
    `bound` — self-overcoming never terminates in a static resting state. -/
theorem overcomeAll_unbounded (power bound : Nat) :
    bound < overcomeAll power (List.replicate (bound + 1) 1) := by
  rw [overcomeAll_eq_add_sum, sumNat_replicate_one]
  omega

/-- Primary published works grounding this module. -/
def willToPowerSources : List Work :=
  [thusSpokeZarathustra, beyondGoodAndEvil, caseOfWagner, twilightOfIdols]

theorem will_to_power_sources_in_corpus :
    allTrue (willToPowerSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
