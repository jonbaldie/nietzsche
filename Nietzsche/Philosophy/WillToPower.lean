import Nietzsche.Basic
import Nietzsche.Corpus

namespace Nietzsche.Philosophy

set_option autoImplicit false

/-!
  # Will to Power, Drive-Hierarchy (*Rangordnung*), Sublimation, and Decadence

  Formalises Nietzsche's drive psychology and theory of power
  (*Beyond Good and Evil* §§12, 13, 19, 36; *Thus Spoke Zarathustra* II
  "On Self-Overcoming"; *Twilight of the Idols* "Morality as Anti-Nature" §1;
  *The Case of Wagner* §7):

  1. **The soul as a social structure of drives** (*BGE* §§12, 19): an agent
     is modelled as a list of drives, each with a vitality `strength` and a
     channel (`raw`, `sublimated`, or `extirpated`).
  2. **Rank-order (*Rangordnung*) vs. Decadence (*CW* §7)**: a drive-system is
     `WellOrdered` when a single commanding drive strictly exceeds every other
     drive in strength (proved unique).  When top drives are tied or the system
     is empty, no unique commander exists (`DecadentAnarchy`).
  3. **Sublimation (*Sublimierung*) vs. Extirpation (*Ausrottung*)**
     (*TI* "Morality as Anti-Nature" §1): extirpating a passion ("castration")
     strictly destroys vitality, whereas spiritualising/sublimating it preserves
     total vitality while redirecting the drive.
  4. **Self-overcoming (*Selbstüberwindung*)** (*Z* II "On Self-Overcoming";
     *BGE* §13): overcoming positive resistance strictly expands power beyond
     static self-preservation, and iterated overcoming is unbounded.
-/

/-- The channel through which a drive expresses its energy. -/
inductive DriveChannel where
  | raw         -- unchannelled instinctual impulse
  | sublimated  -- spiritualised / creatively redirected (*Sublimierung*)
  | extirpated  -- suppressed / castrated (*Ausrottung*)
  deriving DecidableEq, Repr

/-- A single drive in the psyche's social structure (*BGE* §12). -/
structure DriveState where
  name : String
  strength : Nat
  channel : DriveChannel
  deriving DecidableEq, Repr

/-- Total vitality of a system of drives: the sum of their strengths. -/
def totalVitality : List DriveState → Nat
  | [] => 0
  | d :: ds => d.strength + totalVitality ds

/-- **Sublimation (*Sublimierung*)**: redirect matching drives into the
    `sublimated` channel without destroying their strength. -/
def sublimate (p : DriveState → Bool) : List DriveState → List DriveState
  | [] => []
  | d :: ds =>
      (if p d then { d with channel := .sublimated } else d) :: sublimate p ds

/-- **Extirpation (*Ausrottung*, *TI* "Morality as Anti-Nature" §1)**:
    castrate matching drives by zeroing their strength. -/
def extirpate (p : DriveState → Bool) : List DriveState → List DriveState
  | [] => []
  | d :: ds =>
      (if p d then { d with strength := 0, channel := .extirpated } else d) ::
        extirpate p ds

/-- **Sublimation preserves total vitality** for any drive-system and any
    target predicate. -/
theorem sublimate_preserves_vitality (p : DriveState → Bool) (ds : List DriveState) :
    totalVitality (sublimate p ds) = totalVitality ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
      unfold sublimate totalVitality
      cases p d <;> simp [ih]

/-- Extirpation never increases total vitality. -/
theorem extirpate_le_vitality (p : DriveState → Bool) (ds : List DriveState) :
    totalVitality (extirpate p ds) ≤ totalVitality ds := by
  induction ds with
  | nil => exact Nat.le_refl 0
  | cons d rest ih =>
      unfold extirpate totalVitality
      cases p d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.add_le_add_left ih d.strength
      · simp only [↓reduceIte, Nat.zero_add]
        exact Nat.le_trans ih (Nat.le_add_left (totalVitality rest) d.strength)

/-- **Extirpation strictly diminishes vitality** whenever at least one
    targeted drive has positive strength (*TI* "Morality as Anti-Nature" §1). -/
theorem extirpate_strictly_reduces_vitality (p : DriveState → Bool) (ds : List DriveState)
    (h : ∃ d ∈ ds, p d = true ∧ d.strength > 0) :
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
          simp only [↓reduceIte, Nat.zero_add]
          have hle := extirpate_le_vitality p rest
          omega
      | tail _ hmemRest =>
          have hsub := ih ⟨x, hmemRest, hpx, hpos⟩
          unfold extirpate totalVitality
          cases p d
          · simp only [Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [↓reduceIte, Nat.zero_add]
            omega

/-- **Sublimation strictly preserves more vitality than extirpation** whenever
    any targeted passion is alive (`strength > 0`). -/
theorem sublimate_dominates_extirpate (p : DriveState → Bool) (ds : List DriveState)
    (h : ∃ d ∈ ds, p d = true ∧ d.strength > 0) :
    totalVitality (extirpate p ds) < totalVitality (sublimate p ds) := by
  rw [sublimate_preserves_vitality]
  exact extirpate_strictly_reduces_vitality p ds h

/-! ### Rank-Order (*Rangordnung*) and Decadence (*CW* §7) -/

/-- `c` is the commanding drive of `ds` iff `c ∈ ds` and `c` strictly dominates
    every other drive in `ds` in strength. -/
def IsCommander (c : DriveState) (ds : List DriveState) : Prop :=
  c ∈ ds ∧ ∀ d ∈ ds, d ≠ c → d.strength < c.strength

/-- A drive-system is well-ordered (*Rangordnung*) when it has a commanding drive. -/
def WellOrdered (ds : List DriveState) : Prop :=
  ∃ c, IsCommander c ds

/-- Decadence (*CW* §7): anarchy of instincts lacking a commanding hierarchy. -/
def DecadentAnarchy (ds : List DriveState) : Prop :=
  ¬ WellOrdered ds

/-- **Uniqueness of the commander**: a well-ordered psyche has at most one
    commanding drive. -/
theorem commander_unique {ds : List DriveState} {c₁ c₂ : DriveState}
    (h₁ : IsCommander c₁ ds) (h₂ : IsCommander c₂ ds) : c₁ = c₂ := by
  by_cases heq : c₁ = c₂
  · exact heq
  · have hlt₁ : c₂.strength < c₁.strength := h₁.2 c₂ h₂.1 (Ne.symm heq)
    have hlt₂ : c₁.strength < c₂.strength := h₂.2 c₁ h₁.1 heq
    omega

/-- Two distinct drives of equal strength with no stronger drive above them
    yield decadence (anarchy of instincts: no unique commander). -/
theorem tied_top_drives_are_decadent (d₁ d₂ : DriveState)
    (hne : d₁ ≠ d₂) (heq : d₁.strength = d₂.strength) :
    DecadentAnarchy [d₁, d₂] := by
  intro ⟨c, hmem, hdom⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  cases hmem with
  | inl hc =>
      subst hc
      have hlt := hdom d₂ (by simp) (Ne.symm hne)
      omega
  | inr hc =>
      subst hc
      have hlt := hdom d₁ (by simp) hne
      omega

/-! ### Self-Overcoming (*Selbstüberwindung*, *Z* II, *BGE* §13) -/

/-- Overcoming a resistance `r` adds that overcome resistance to power. -/
def overcome (power resistance : Nat) : Nat :=
  power + resistance

/-- Iterated self-overcoming across a sequence of resistances. -/
def overcomeAll (power : Nat) : List Nat → Nat
  | [] => power
  | r :: rs => overcomeAll (overcome power r) rs

/-- Overcoming positive resistance strictly increases power, unlike static
    self-preservation (`resistance = 0`, *BGE* §13). -/
theorem overcome_strictly_increases (power resistance : Nat) (hr : resistance > 0) :
    power < overcome power resistance := by
  unfold overcome
  omega

/-- Self-overcoming is unbounded: for any power level `p` and any target `bound`,
    there exists a positive resistance whose overcoming surpasses `bound`. -/
theorem self_overcoming_unbounded (power bound : Nat) :
    ∃ r, r > 0 ∧ bound < overcome power r := by
  refine ⟨bound + 1, by omega, ?_⟩
  unfold overcome
  omega

/-- Primary published works grounding this module. -/
def willToPowerSources : List Work :=
  [thusSpokeZarathustra, beyondGoodAndEvil, caseOfWagner, twilightOfIdols]

theorem will_to_power_sources_in_corpus :
    allTrue (willToPowerSources.map fun w =>
      containsString w.germanTitle (allPublishedWorks.map Work.germanTitle)) = true := rfl

end Nietzsche.Philosophy
