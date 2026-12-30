module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.CharP.Two

/-!
Finite fractional allocations, pricing, and systematic optima.
Use arbitrary finite types to permit subtypes of monomials and binary tuples.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def Recover (G : I → X → ZMod 2) (i : I) (R : Finset X) : Prop :=
  ∀ j, ∑ x ∈ R, G j x = if j = i then 1 else 0

noncomputable def Load (f : I → Finset X → ℝ) (x : X) : ℝ :=
  ∑ i, ∑ R : Finset X, if x ∈ R then f i R else 0

/-- Extend each row by zero to all subsets. Nonnegative demands follow by summing. -/
def Serves (G : I → X → ZMod 2) (μ : X → ℝ) (a : I → ℝ) : Prop :=
  ∃ f : I → Finset X → ℝ, (∀ i R, 0 ≤ f i R) ∧
    (∀ i R, ¬ Recover G i R → f i R = 0) ∧
    (∀ i, ∑ R, f i R = a i) ∧ (∀ x, Load f x ≤ μ x)

def Word (G : I → X → ZMod 2) (u : I → ZMod 2) (x : X) : ZMod 2 :=
  ∑ j, u j * G j x

def Systematic (G : I → X → ZMod 2) (s : I ↪ X) : Prop :=
  ∀ i j, G j (s i) = if j = i then 1 else 0

/-- Only a lower bound on the dual distance is required. -/
def DualBound (G : I → X → ZMod 2) (d : ℕ) : Prop :=
  ∀ D : Finset X, D.Nonempty → (∀ j, ∑ x ∈ D, G j x = 0) → d ≤ D.card

def Totals (G : I → X → ZMod 2) (μ : X → ℝ) : Set ℝ :=
  {z | ∃ a, Serves G μ a ∧ ∑ i, a i = z}

variable {G : I → X → ZMod 2} {μ : X → ℝ} {a : I → ℝ} {s : I ↪ X}

/-- Weak LP duality. No minimum or choice of a minimizing recovery is needed.
Use a support S for prices, e.g. a union of Hamming layers. -/
theorem price_bound (ha : Serves G μ a) (S : Finset X) (w : X → ℝ)
    (p : I → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hp : ∀ i R, Recover G i R → p i ≤ ∑ x ∈ S, if x ∈ R then w x else 0) :
    ∑ i, p i * a i ≤ ∑ x ∈ S, w x * μ x := by
  obtain ⟨f, hf, hz, hrow, hcap⟩ := ha
  calc
    _ = ∑ i, ∑ R, p i * f i R := by simp_rw [← hrow, mul_sum]
    _ ≤ ∑ i, ∑ R, ∑ x ∈ S, w x * (if x ∈ R then f i R else 0) := by
      refine sum_le_sum fun i _ => sum_le_sum fun R _ => ?_
      by_cases h : Recover G i R
      · have h' := mul_le_mul_of_nonneg_right (hp i R h) (hf i R)
        rw [sum_mul] at h'
        simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using h'
      · simp [hz i R h]
    _ = ∑ x ∈ S, w x * Load f x := by
      rw [sum_comm_cycle]
      simp only [Load, mul_sum]
    _ ≤ _ := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hcap x) (hw x hx)

/-- Every recovery of an object in T must use at least one server in S. -/
theorem cover_cut (ha : Serves G μ a) (T : Finset I) (S : Finset X)
    (hit : ∀ i ∈ T, ∀ R, Recover G i R → (R ∩ S).Nonempty) :
    ∑ i ∈ T, a i ≤ ∑ x ∈ S, μ x := by
  have h := price_bound ha S (fun _ => 1) (fun i => if i ∈ T then 1 else 0)
    (fun _ _ => zero_le_one)
  have hcost : ∀ i R, Recover G i R →
      (if i ∈ T then (1 : ℝ) else 0) ≤ ∑ x ∈ S, if x ∈ R then (1 : ℝ) else 0 := by
    intro i R hr
    have h0 : ∀ x ∈ S, (0 : ℝ) ≤ if x ∈ R then (1 : ℝ) else 0 :=
      fun x _ => by split <;> simp
    by_cases hi : i ∈ T
    · obtain ⟨x, hx⟩ := hit i hi R hr
      obtain ⟨hxR, hxS⟩ := mem_inter.mp hx
      simpa only [ite_eq_left hi, ite_eq_left hxR] using single_le_sum h0 hxS
    · rw [ite_eq_right hi]
      exact sum_nonneg h0
  have h' := h hcost
  have ht : univ.filter (fun i => i ∈ T) = T := by ext; simp
  simpa only [ite_mul, one_mul, zero_mul, ← sum_filter, ht] using h'

omit [Fintype X] [DecidableEq X] in
theorem recover_word {i : I} {R : Finset X} (hr : Recover G i R) (u : I → ZMod 2) :
    ∑ x ∈ R, Word G u x = u i := by
  unfold Recover at hr
  unfold Word
  rw [sum_comm]
  simp_rw [← mul_sum, hr]
  simp [mul_ite]

theorem codeword_cut (ha : Serves G μ a) (u : I → ZMod 2) :
    ∑ i ∈ univ.filter (fun i => u i = 1), a i ≤
    ∑ x ∈ univ.filter (fun x => Word G u x ≠ 0), μ x := by
  apply cover_cut ha
  intro i hi R hr
  have hn : ∑ x ∈ R, Word G u x ≠ 0 := by
    rw [recover_word hr, (mem_filter.mp hi).2]
    exact one_ne_zero
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, hne⟩⟩⟩

/-- The direct (singleton) routing witnesses attainment, even with zero capacities. -/
theorem singleton_serves (hs : Systematic G s) (hμ : ∀ x, 0 ≤ μ x) :
    Serves G μ (fun i => μ (s i)) := by
  let f : I → Finset X → ℝ := fun i R => if R = {s i} then μ (s i) else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i R
    dsimp [f]
    split
    · exact hμ _
    · exact le_rfl
  · intro i R hn
    exact ite_eq_right (show R ≠ {s i} from fun he => hn (by
      subst R
      intro j
      simpa using hs i j))
  · intro i
    simp [f]
  · intro x
    have hterm (i : I) :
        (∑ R : Finset X, if x ∈ R then f i R else 0) =
        if x = s i then μ (s i) else 0 := by
      rw [sum_eq_single_of_mem ({s i} : Finset X) (mem_univ _)]
      · simp [f]
      · intro R _ hne
        simp [f, hne]
    unfold Load
    simp_rw [hterm]
    by_cases hx : ∃ i, x = s i
    · obtain ⟨i, rfl⟩ := hx
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp
      · intro j _ hj
        exact ite_eq_right (fun he => hj (s.injective he.symm))
    · have hne (i : I) : x ≠ s i := fun he => hx ⟨i, he⟩
      simpa [hne] using hμ x

/-- Reusable for part (b) once the RM intersection argument is available. -/
theorem systematic_optimal (hs : Systematic G s) (hμ : ∀ x, 0 ≤ μ x)
    (hit : ∀ i R, Recover G i R → (R ∩ univ.image s).Nonempty) :
    IsGreatest (Totals G μ) (∑ x ∈ univ.image s, μ x) := by
  constructor
  · refine ⟨_, singleton_serves hs hμ, ?_⟩
    rw [sum_image s.injective.injOn]
  · rintro z ⟨a, ha, rfl⟩
    exact cover_cut ha univ (univ.image s) (fun i _ => hit i)

theorem recovery_hits (hs : Systematic G s) {d : ℕ} (hd : DualBound G d)
    (h : Fintype.card X - Fintype.card I < d - 1)
    (i : I) (R : Finset X) (hr : Recover G i R) : (R ∩ univ.image s).Nonempty := by
  by_contra hn
  have hout : ∀ x ∈ R, x ∉ univ.image s :=
    fun x hx hxS => hn ⟨x, mem_inter.mpr ⟨hx, hxS⟩⟩
  have hsi : s i ∉ R := fun hx => hout _ hx (mem_image_of_mem s (mem_univ i))
  have hsub : R ⊆ univ \ univ.image s :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _, hout x hx⟩
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ s.injective,
    card_univ, card_univ] at hc
  have hdual : ∀ j, ∑ x ∈ insert (s i) R, G j x = 0 := by
    intro j
    rw [sum_insert hsi, hs i j, hr j, CharTwo.add_self_eq_zero]
  have hd' := hd _ ⟨s i, mem_insert_self _ _⟩ hdual
  rw [card_insert_of_notMem hsi] at hd'
  omega

theorem basis_a (hs : Systematic G s) (hμ : ∀ x, 0 ≤ μ x)
    {d : ℕ} (hd : DualBound G d) (h : Fintype.card X - Fintype.card I < d - 1) :
    (∀ i R, Recover G i R → (R ∩ univ.image s).Nonempty) ∧
    IsGreatest (Totals G μ) (∑ x ∈ univ.image s, μ x) := by
  have hit := recovery_hits hs hd h
  exact ⟨hit, systematic_optimal hs hμ hit⟩

/-- Operational implication of the intersection bound in Remark 3.
For the paper take c = B(r,m) - 2 and S = univ.image s. -/
theorem surcharge (ha : Serves G μ a) (s : I ↪ X) {c : ℝ} (hc : 0 ≤ c)
    (hit : ∀ i R, Recover G i R → R ≠ {s i} →
      1 + c ≤ ∑ x ∈ univ.image s, if x ∈ R then (1 : ℝ) else 0) :
    (∑ i, a i) + c * (∑ i, max (a i - μ (s i)) 0) ≤ ∑ x ∈ univ.image s, μ x := by
  classical
  let w : X → ℝ := fun x => if ∃ i, x = s i ∧ μ x < a i then 1 + c else 1
  have hw (x : X) : 1 ≤ w x := by
    unfold w
    split <;> linarith
  have hw' (x : X) : w x ≤ 1 + c := by
    unfold w
    split <;> linarith
  have hpos (x : X) : 0 ≤ w x := zero_le_one.trans (hw x)
  have hp : ∀ i R, Recover G i R →
      w (s i) ≤ ∑ x ∈ univ.image s, if x ∈ R then w x else 0 := by
    intro i R hr
    by_cases he : R = {s i}
    · subst R
      simp only [mem_singleton, sum_ite_eq', ite_eq_left (mem_image_of_mem s (mem_univ i)), le_refl]
    · refine (hw' _).trans ((hit i R hr he).trans ?_)
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ R
      · simpa only [ite_eq_left hx] using hw x
      · simp [hx]
  have h := price_bound ha (univ.image s) w (fun i => w (s i)) (fun x _ => hpos x) hp
  rw [sum_image s.injective.injOn] at h
  rw [sum_image s.injective.injOn, mul_sum, ← sum_add_distrib]
  have heq (i : I) :
      a i + c * max (a i - μ (s i)) 0 =
      w (s i) * a i - w (s i) * μ (s i) + μ (s i) := by
    by_cases hi : μ (s i) < a i
    · have he : ∃ j, s i = s j ∧ μ (s i) < a j := ⟨i, rfl, hi⟩
      rw [max_eq_left (sub_nonneg.mpr hi.le)]
      unfold w
      rw [ite_eq_left he]
      linarith
    · have he : ¬ ∃ j, s i = s j ∧ μ (s i) < a j := by
        rintro ⟨j, hj, hlt⟩
        have hij := s.injective hj
        subst j
        exact hi hlt
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
      unfold w
      rw [ite_eq_right he]
      simp
  simp_rw [heq]
  rw [sum_add_distrib, sum_sub_distrib]
  exact add_le_of_nonpos_left (sub_nonpos.mpr h)

/-- A single recovery action. -/
noncomputable def request (i : I) (b : ℝ) (j : I) : ℝ := if j = i then b else 0

/-- Server budget actually consumed by a recovery action. -/
noncomputable def cost (R : Finset X) (b : ℝ) (x : X) : ℝ := if x ∈ R then b else 0

theorem serve_one {i : I} {R : Finset X} (hr : Recover G i R) {b : ℝ} (hb : 0 ≤ b) :
    Serves G (cost R b) (request i b) := by
  let f (j : I) (T : Finset X) := if T = R then request i b j else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro j T
    unfold f request
    split_ifs <;> first | exact hb | exact le_rfl
  · intro j T hn
    by_cases h : T = R
    · subst T
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [f, request, hji]
    · simp [f, h]
  · intro j
    simp [f]
  · intro x
    have term (j : I) :
        (∑ T : Finset X, if x ∈ T then f j T else 0) =
        if x ∈ R then request i b j else 0 := by
      rw [sum_eq_single_of_mem R (mem_univ _)]
      · simp [f]
      · intro T _ ht
        simp [f, ht]
    unfold Load
    simp_rw [term]
    by_cases hx : x ∈ R <;> simp [hx, request, cost]

theorem Serves.mono (ha : Serves G μ a) {ν : X → ℝ} (h : ∀ x, μ x ≤ ν x) :
    Serves G ν a := by
  obtain ⟨f, hf, hz, hr, hc⟩ := ha
  exact ⟨f, hf, hz, hr, fun x => (hc x).trans (h x)⟩

theorem Serves.add (ha : Serves G μ a) {ν : X → ℝ} {b : I → ℝ} (hb : Serves G ν b) :
    Serves G (fun x => μ x + ν x) (fun i => a i + b i) := by
  obtain ⟨f, hf, hz, hr, hc⟩ := ha
  obtain ⟨g, hg, hg0, hgr, hgc⟩ := hb
  refine ⟨fun i R => f i R + g i R, fun i R => add_nonneg (hf i R) (hg i R),
    fun i R h => by simp [hz i R h, hg0 i R h],
    fun i => by rw [sum_add_distrib, hr, hgr], ?_⟩
  intro x
  have h := add_le_add (hc x) (hgc x)
  simpa only [Load, ← sum_add_distrib, ite_add_ite, add_zero] using h

theorem Serves.sum {Y : Type} (T : Finset Y) (b : Y → I → ℝ) (ν : Y → X → ℝ)
    (h : ∀ y ∈ T, Serves G (ν y) (b y)) :
    Serves G (fun x => ∑ y ∈ T, ν y x) (fun i => ∑ y ∈ T, b y i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl,
      fun _ => by simp, fun _ => by simp [Load]⟩
  | @insert y t hy ih =>
    simp only [sum_insert hy]
    exact (h _ (mem_insert_self _ _)).add (ih fun z hz => h z (mem_insert_of_mem hz))

theorem Serves.nonneg (ha : Serves G μ a) (i : I) : 0 ≤ a i := by
  obtain ⟨f, hf, _, hr, _⟩ := ha
  rw [← hr]
  exact sum_nonneg fun R _ => hf i R

/-- Order statistics of the original service region. -/
def Symmetric (G : I → X → ZMod 2) (μ : X → ℝ) : Set ℝ :=
  {z | Serves G μ (fun _ => z)}

def Peaks (G : I → X → ZMod 2) (μ : X → ℝ) (i : I) : Set ℝ :=
  {z | Serves G μ (request i z)}

def Ratios (G : I → X → ZMod 2) (μ : X → ℝ) (peak : I → ℝ) : Set ℝ :=
  {z | ∃ a, Serves G μ a ∧ ∑ i, a i / peak i = z}

theorem uniform_systematic [Nonempty I] (hs : Systematic G s)
    (hit : ∀ i R, Recover G i R → (R ∩ univ.image s).Nonempty) :
    IsGreatest (Totals G (fun _ => 1)) (Fintype.card I : ℝ) ∧
    IsGreatest (Symmetric G (fun _ => 1)) 1 ∧
    ∀ c : ℝ, 0 ≤ c →
      IsGreatest (Ratios G (fun _ => 1) (fun _ => c)) ((Fintype.card I : ℝ) / c) := by
  have ht : IsGreatest (Totals G (fun _ => 1)) (Fintype.card I : ℝ) := by
    simpa [card_image_of_injective _ s.injective] using systematic_optimal hs (fun _ => zero_le_one) hit
  refine ⟨ht, ⟨singleton_serves hs fun _ => zero_le_one, ?_⟩, ?_⟩
  · intro z hz
    have h := ht.2 (show (∑ _ : I, z) ∈ Totals G (fun _ => 1) from ⟨_, hz, rfl⟩)
    have hp : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
    apply le_of_mul_le_mul_left _ hp
    simpa using h
  · intro c hc
    constructor
    · obtain ⟨a, ha, h⟩ := ht.1
      exact ⟨a, ha, by simp only [div_eq_mul_inv, ← sum_mul, h]⟩
    · rintro z ⟨a, ha, rfl⟩
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (ht.2 ⟨a, ha, rfl⟩) hc

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
