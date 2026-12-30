import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Channels
import Mathlib.Analysis.Convex.Basic

/-! The inner region in table form, its elementary closure properties, and the operation that
removes an auxiliary. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

variable {X X' Y Z Y' Z' V V₁ V₂ : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
  [Fintype Y'] [Fintype Z'] [Fintype V] [Fintype V₁] [Fintype V₂]

/-! ### Homogeneity of the table functionals -/

lemma sum_nonneg_fun {ι : Type} (s : Finset ι) {v : ι → X → ℝ} (h : ∀ i, 0 ≤ v i) :
    0 ≤ ∑ i ∈ s, v i := Finset.sum_nonneg fun i _ => h i

/-- `G` is homogeneous on nonnegative vectors. -/
def Hom (G : (X → ℝ) → ℝ) : Prop := ∀ c : ℝ, 0 ≤ c → ∀ v, 0 ≤ v → G (c • v) = c * G v

lemma gam_hom (A : DMC X Y) (B : DMC X Z) : Hom (gam A B) := fun _ hc _ hv => gam_smul A B hc hv

lemma D_smul {G : (X → ℝ) → ℝ} (hG : Hom G) {c : ℝ} (hc : 0 ≤ c) {m : V₁ → V₂ → X → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) :
    D0 G (fun a b => c • m a b) = c * D0 G m ∧ D1 G (fun a b => c • m a b) = c * D1 G m ∧
    D2 G (fun a b => c • m a b) = c * D2 G m ∧ D3 G (fun a b => c • m a b) = c * D3 G m := by
  have h1 : ∀ a, 0 ≤ ∑ b, m a b := fun a => sum_nonneg_fun _ (hm a)
  have h2 : ∀ b, 0 ≤ ∑ a, m a b := fun b => sum_nonneg_fun _ fun a => hm a b
  simp only [D0, D1, D2, D3, ← Finset.smul_sum]
  refine ⟨hG c hc _ (sum_nonneg_fun _ h1), ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => hG c hc _ (h1 a)
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => hG c hc _ (h2 b)
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hG c hc _ (hm a b)

lemma mi_smul {c : ℝ} (hc : 0 ≤ c) {t : V₁ → V₂ → ℝ} (ht : ∀ a b, 0 ≤ t a b) :
    mi (fun a b => c * t a b) = c * mi t := by
  unfold mi
  simp only [← Finset.mul_sum]
  have e1 : ∀ a, negPLogP (c * ∑ b, t a b) = c * negPLogP (∑ b, t a b) + (∑ b, t a b) * negPLogP c :=
    fun a => negPLogP_mul hc (Finset.sum_nonneg fun b _ => ht a b)
  have e2 : ∀ b, negPLogP (c * ∑ a, t a b) = c * negPLogP (∑ a, t a b) + (∑ a, t a b) * negPLogP c :=
    fun b => negPLogP_mul hc (Finset.sum_nonneg fun a _ => ht a b)
  have e3 : ∀ a b, negPLogP (c * t a b) = c * negPLogP (t a b) + t a b * negPLogP c :=
    fun a b => negPLogP_mul hc (ht a b)
  rw [negPLogP_mul hc (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ht a b)]
  simp only [e1, e2, e3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b a => t a b)]
  ring

lemma pen_smul (A : DMC X Y) {c : ℝ} (hc : 0 ≤ c) {m : V₁ → V₂ → X → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) : pen A (fun a b => c • m a b) = c * pen A m := by
  simp only [pen_eq_mi, out_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mi_smul hc fun a b => out_nonneg A (hm a b) y

lemma rate_smul (A : DMC X Y) (B : DMC X Z) {c : ℝ} (hc : 0 ≤ c) {m : V₁ → V₂ → X → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) :
    rate1 A B (fun a b => c • m a b) = c * rate1 A B m ∧
    rate2 A B (fun a b => c • m a b) = c * rate2 A B m := by
  obtain ⟨h0, _, h2, h3⟩ := D_smul (gam_hom A B) hc hm
  unfold rate1 rate2 relax1 relax2
  rw [pen_smul A hc hm, h0, h2, h3]
  constructor <;> ring

lemma tmass_smul (c : ℝ) (m : V₁ → V₂ → X → ℝ) : tmass (fun a b => c • m a b) = c * tmass m := by
  simp [tmass, mass_smul, Finset.mul_sum]

lemma tmass_nonneg {m : V₁ → V₂ → X → ℝ} (hm : ∀ a b, 0 ≤ m a b) : 0 ≤ tmass m :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mass_nonneg (hm a b)

lemma tmass_eq (m : V₁ → V₂ → X → ℝ) : tmass m = mass (∑ a, ∑ b, m a b) := by
  simp [tmass, mass_sum]

lemma tmass_swap (m : V₁ → V₂ → X → ℝ) : tmass (fun b a => m a b) = tmass m := Finset.sum_comm

/-! ### The inner region -/

/-- The inner-bound region of the marginal pair `(A, B)`, in table form. The index `u` is the
time-sharing variable. -/
def InnerH (A : DMC X Y) (B : DMC X Z) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ (U V₁ V₂ : Type) (_ : Fintype U) (_ : Fintype V₁) (_ : Fintype V₂)
    (m : U → V₁ → V₂ → X → ℝ), (∀ u a b, 0 ≤ m u a b) ∧ ∑ u, tmass (m u) = 1 ∧
    R.1 ≤ ∑ u, rate1 A B (m u) ∧ R.2 ≤ ∑ u, rate2 A B (m u)}

lemma InnerH.mono {A : DMC X Y} {B : DMC X Z} {R P : ℝ × ℝ} (h : R ∈ InnerH A B)
    (h1 : 0 ≤ P.1) (h2 : 0 ≤ P.2) (h3 : P.1 ≤ R.1) (h4 : P.2 ≤ R.2) : P ∈ InnerH A B := by
  obtain ⟨_, _, U, V₁, V₂, _, _, _, m, hm, h, h5, h6⟩ := h
  exact ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3.trans h5, h4.trans h6⟩

/-- A family of tables with total mass `c > 0` gives a point after division by `c`. -/
lemma InnerH.of_family {A : DMC X Y} {B : DMC X Z} {U : Type} [Fintype U]
    {m : U → V₁ → V₂ → X → ℝ} (hm : ∀ u a b, 0 ≤ m u a b) {c : ℝ} (hc : 0 < c)
    (h : ∑ u, tmass (m u) = c) {R : ℝ × ℝ} (h1 : 0 ≤ R.1) (h2 : 0 ≤ R.2)
    (h3 : R.1 ≤ ∑ u, rate1 A B (m u)) (h4 : R.2 ≤ ∑ u, rate2 A B (m u)) :
    (R.1 / c, R.2 / c) ∈ InnerH A B := by
  have hi : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  refine ⟨div_nonneg h1 hc.le, div_nonneg h2 hc.le, U, V₁, V₂, inferInstance, inferInstance, inferInstance,
    fun u a b => c⁻¹ • m u a b, fun u a b => smul_nonneg hi (hm u a b), ?_, ?_, ?_⟩
  · simp only [tmass_smul, ← Finset.mul_sum, h]; exact inv_mul_cancel₀ hc.ne'
  · simp only [fun u => (rate_smul A B hi (hm u)).1, ← Finset.mul_sum]
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left h3 hi
  · simp only [fun u => (rate_smul A B hi (hm u)).2, ← Finset.mul_sum]
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left h4 hi

lemma InnerH.swap {A : DMC X Y} {B : DMC X Z} {R : ℝ × ℝ} (h : R ∈ InnerH A B) :
    (R.2, R.1) ∈ InnerH B A := by
  obtain ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h5, h6⟩ := h
  refine ⟨h2, h1, U, V₂, V₁, inferInstance, inferInstance, inferInstance, fun u b a => m u a b, fun u b a => hm u a b, ?_, ?_, ?_⟩
  · simpa only [tmass_swap] using h
  · simpa only [(rate_swap A B _).1] using h6
  · simpa only [(rate_swap A B _).2] using h5

/-! ### Injecting tables into larger auxiliary alphabets -/

/-- Extend a table by zero along injections given as sum types. -/
def ext (m : V₁ → V₂ → X → ℝ) {W₁ W₂ : Type} : V₁ ⊕ W₁ → V₂ ⊕ W₂ → X → ℝ
  | .inl a, .inl b => m a b
  | _, _ => 0

def ext' (m : V₁ → V₂ → X → ℝ) {W₁ W₂ : Type} : W₁ ⊕ V₁ → W₂ ⊕ V₂ → X → ℝ
  | .inr a, .inr b => m a b
  | _, _ => 0

lemma D_ext {G : (X → ℝ) → ℝ} (h0 : G 0 = 0) (m : V₁ → V₂ → X → ℝ) (W₁ W₂ : Type) [Fintype W₁]
    [Fintype W₂] :
    D0 G (ext m (W₁ := W₁) (W₂ := W₂)) = D0 G m ∧ D1 G (ext m (W₁ := W₁) (W₂ := W₂)) = D1 G m ∧
    D2 G (ext m (W₁ := W₁) (W₂ := W₂)) = D2 G m ∧ D3 G (ext m (W₁ := W₁) (W₂ := W₂)) = D3 G m := by
  simp [D0, D1, D2, D3, Fintype.sum_sum_type, ext, h0]

lemma D_ext' {G : (X → ℝ) → ℝ} (h0 : G 0 = 0) (m : V₁ → V₂ → X → ℝ) (W₁ W₂ : Type) [Fintype W₁]
    [Fintype W₂] :
    D0 G (ext' m (W₁ := W₁) (W₂ := W₂)) = D0 G m ∧ D1 G (ext' m (W₁ := W₁) (W₂ := W₂)) = D1 G m ∧
    D2 G (ext' m (W₁ := W₁) (W₂ := W₂)) = D2 G m ∧
    D3 G (ext' m (W₁ := W₁) (W₂ := W₂)) = D3 G m := by
  simp [D0, D1, D2, D3, Fintype.sum_sum_type, ext', h0]

lemma ent_out_zero (A : DMC X Y) : ent (out A 0) = 0 := by rw [out_zero, ent_zero]

lemma rate_ext (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) (W₁ W₂ : Type) [Fintype W₁]
    [Fintype W₂] :
    rate1 A B (ext m (W₁ := W₁) (W₂ := W₂)) = rate1 A B m ∧
    rate2 A B (ext m (W₁ := W₁) (W₂ := W₂)) = rate2 A B m ∧
    tmass (ext m (W₁ := W₁) (W₂ := W₂)) = tmass m := by
  obtain ⟨h0, h1, h2, h3⟩ := D_ext (gam_zero A B) m W₁ W₂
  obtain ⟨k0, k1, k2, k3⟩ := D_ext (G := fun v => ent (out A v)) (ent_out_zero A) m W₁ W₂
  obtain ⟨_, _, _, t⟩ := D_ext (G := mass) (by simp [mass]) m W₁ W₂
  refine ⟨?_, ?_, t⟩ <;> simp [rate1, rate2, relax1, relax2, pen, h0, h2, h3, k0, k1, k2, k3]

lemma rate_ext' (A : DMC X Y) (B : DMC X Z) (m : V₁ → V₂ → X → ℝ) (W₁ W₂ : Type) [Fintype W₁]
    [Fintype W₂] :
    rate1 A B (ext' m (W₁ := W₁) (W₂ := W₂)) = rate1 A B m ∧
    rate2 A B (ext' m (W₁ := W₁) (W₂ := W₂)) = rate2 A B m ∧
    tmass (ext' m (W₁ := W₁) (W₂ := W₂)) = tmass m := by
  obtain ⟨h0, h1, h2, h3⟩ := D_ext' (gam_zero A B) m W₁ W₂
  obtain ⟨k0, k1, k2, k3⟩ := D_ext' (G := fun v => ent (out A v)) (ent_out_zero A) m W₁ W₂
  obtain ⟨_, _, _, t⟩ := D_ext' (G := mass) (by simp [mass]) m W₁ W₂
  refine ⟨?_, ?_, t⟩ <;> simp [rate1, rate2, relax1, relax2, pen, h0, h2, h3, k0, k1, k2, k3]

lemma tmass_ext (m : V₁ → V₂ → X → ℝ) (W₁ W₂ : Type) [Fintype W₁] [Fintype W₂] :
    tmass (ext m (W₁ := W₁) (W₂ := W₂)) = tmass m ∧
    tmass (ext' m (W₁ := W₁) (W₂ := W₂)) = tmass m :=
  ⟨(D_ext (G := mass) (by simp [mass]) m W₁ W₂).2.2.2, (D_ext' (G := mass) (by simp [mass]) m W₁ W₂).2.2.2⟩

theorem InnerH.convex (A : DMC X Y) (B : DMC X Z) : Convex ℝ (InnerH A B) := by
  rintro R hR P hP s t hs ht hst
  obtain ⟨h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4⟩ := hR
  obtain ⟨p1, p2, U', V₁', V₂', _, _, _, m', hm', h', p3, p4⟩ := hP
  refine ⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity,
    by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity,
    U ⊕ U', V₁ ⊕ V₁', V₂ ⊕ V₂', inferInstance, inferInstance, inferInstance,
    Sum.elim (fun u a b => s • ext (m u) a b) (fun u a b => t • ext' (m' u) a b), ?_, ?_, ?_, ?_⟩
  · rintro (u | u) (a | a) (b | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, ext, ext'] <;>
      first
        | exact smul_nonneg hs (hm _ _ _)
        | exact smul_nonneg ht (hm' _ _ _)
        | simp
  all_goals
    have e : ∀ u a b, 0 ≤ ext (m u) (W₁ := V₁') (W₂ := V₂') a b := by
      rintro u (a | a) (b | b) <;> simp only [ext] <;> first | exact hm _ _ _ | exact le_rfl
    have e' : ∀ u a b, 0 ≤ ext' (m' u) (W₁ := V₁) (W₂ := V₂) a b := by
      rintro u (a | a) (b | b) <;> simp only [ext'] <;> first | exact hm' _ _ _ | exact le_rfl
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, tmass_smul, fun u => (rate_smul A B hs (e u)).1,
      fun u => (rate_smul A B hs (e u)).2, fun u => (rate_smul A B ht (e' u)).1,
      fun u => (rate_smul A B ht (e' u)).2, rate_ext, rate_ext', tmass_ext,
      ← Finset.mul_sum]
  · rw [h, h']; linarith
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h3 hs) (mul_le_mul_of_nonneg_left p3 ht)
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h4 hs) (mul_le_mul_of_nonneg_left p4 ht)

/-! ### Making an auxiliary constant -/

open Classical in
/-- Move all mass of the first auxiliary to the value `a₀`. -/
def merge1 (a₀ : V₁) (m : V₁ → V₂ → X → ℝ) : V₁ → V₂ → X → ℝ :=
  fun a b => if a = a₀ then ∑ a', m a' b else 0

lemma merge1_nonneg (a₀ : V₁) {m : V₁ → V₂ → X → ℝ} (hm : ∀ a b, 0 ≤ m a b) (a : V₁) (b : V₂) :
    0 ≤ merge1 a₀ m a b := by
  unfold merge1; split_ifs
  · exact sum_nonneg_fun _ fun a => hm a b
  · exact le_rfl

open Classical in
lemma D_merge1 {G : (X → ℝ) → ℝ} (h0 : G 0 = 0) (a₀ : V₁) (m : V₁ → V₂ → X → ℝ) :
    D0 G (merge1 a₀ m) = D0 G m ∧ D1 G (merge1 a₀ m) = D0 G m ∧
    D2 G (merge1 a₀ m) = D2 G m ∧ D3 G (merge1 a₀ m) = D2 G m := by
  have e : ∀ a, ∑ b, merge1 a₀ m a b = if a = a₀ then ∑ b, ∑ a', m a' b else 0 := by
    intro a; unfold merge1; split_ifs <;> simp
  have e' : ∀ b, ∑ a, merge1 a₀ m a b = ∑ a', m a' b := by
    intro b; simp [merge1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold D0; simp only [e]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
  · unfold D1 D0; simp only [e, apply_ite G, h0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
  · unfold D2; simp only [e']
  · unfold D3 D2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [merge1, apply_ite G, h0, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma rate_merge1 (A : DMC X Y) (B : DMC X Z) (a₀ : V₁) (m : V₁ → V₂ → X → ℝ) :
    rate1 A B (merge1 a₀ m) = 0 ∧ rate2 A B (merge1 a₀ m) = relax2 A B m ∧
    tmass (merge1 a₀ m) = tmass m := by
  obtain ⟨h0, h1, h2, h3⟩ := D_merge1 (gam_zero A B) a₀ m
  obtain ⟨k0, k1, k2, k3⟩ := D_merge1 (G := fun v => ent (out A v)) (ent_out_zero A) a₀ m
  obtain ⟨_, _, _, t⟩ := D_merge1 (G := mass) (by simp [mass]) a₀ m
  refine ⟨?_, ?_, ?_⟩
  · simp [rate1, relax1, pen, h2, h3, k0, k1, k2, k3]
  · simp [rate2, relax2, pen, h0, h2, k0, k1, k2, k3]
  · change D3 mass _ = D3 mass _
    rw [t]
    simp only [D2, D3, mass_sum]; exact Finset.sum_comm

/-- Make the second auxiliary constant. -/
def merge2 (b₀ : V₂) (m : V₁ → V₂ → X → ℝ) : V₁ → V₂ → X → ℝ :=
  fun a b => merge1 b₀ (fun b a => m a b) b a

lemma merge2_nonneg (b₀ : V₂) {m : V₁ → V₂ → X → ℝ} (hm : ∀ a b, 0 ≤ m a b) (a : V₁) (b : V₂) :
    0 ≤ merge2 b₀ m a b := merge1_nonneg b₀ (fun b a => hm a b) b a

lemma rate_merge2 (A : DMC X Y) (B : DMC X Z) (b₀ : V₂) (m : V₁ → V₂ → X → ℝ) :
    rate1 A B (merge2 b₀ m) = D0 (gam A B) m - D1 (gam A B) m ∧ rate2 A B (merge2 b₀ m) = 0 ∧
    tmass (merge2 b₀ m) = tmass m := by
  obtain ⟨h1, h2, h3⟩ := rate_merge1 B A b₀ (fun b a => m a b)
  refine ⟨?_, ?_, ?_⟩
  · rw [← (rate_swap A B (merge2 b₀ m)).2]
    change rate2 B A (merge1 b₀ fun b a => m a b) = _
    rw [h2]; unfold relax2
    obtain ⟨n0, n1, _, _⟩ := D_neg (gam A B) (gam B A) (gam_swap A B) m
    rw [D2_swap, D0_swap, n0, n1]; ring
  · rw [← (rate_swap A B (merge2 b₀ m)).1]; exact h1
  · rw [← tmass_swap, ← tmass_swap m]; exact h3

lemma empty_table {G : (X → ℝ) → ℝ} (h0 : G 0 = 0) (m : V₁ → V₂ → X → ℝ)
    (h : IsEmpty V₁ ∨ IsEmpty V₂) : D0 G m = 0 ∧ D1 G m = 0 ∧ D2 G m = 0 ∧ D3 G m = 0 := by
  rcases h with h | h <;> simp [D0, D1, D2, D3, h0]

/-- Negative rates can be clipped to zero by dropping auxiliaries. -/
theorem exists_clip (A : DMC X Y) (B : DMC X Z) {m : V₁ → V₂ → X → ℝ}
    (hm : ∀ a b, 0 ≤ m a b) : ∃ m' : V₁ → V₂ → X → ℝ, (∀ a b, 0 ≤ m' a b) ∧ tmass m' = tmass m ∧
      max 0 (rate1 A B m) ≤ rate1 A B m' ∧ max 0 (rate2 A B m) ≤ rate2 A B m' := by
  rcases isEmpty_or_nonempty V₁ with h | ⟨⟨a₀⟩⟩
  · obtain ⟨h0, h1, h2, h3⟩ := empty_table (gam_zero A B) m (.inl h)
    obtain ⟨k0, k1, k2, k3⟩ := empty_table (G := fun v => ent (out A v)) (ent_out_zero A) m (.inl h)
    refine ⟨m, hm, rfl, ?_, ?_⟩ <;>
      simp [rate1, rate2, relax1, relax2, pen, h0, h2, h3, k0, k1, k2, k3]
  rcases isEmpty_or_nonempty V₂ with h | ⟨⟨b₀⟩⟩
  · obtain ⟨h0, h1, h2, h3⟩ := empty_table (gam_zero A B) m (.inr h)
    obtain ⟨k0, k1, k2, k3⟩ := empty_table (G := fun v => ent (out A v)) (ent_out_zero A) m (.inr h)
    refine ⟨m, hm, rfl, ?_, ?_⟩ <;>
      simp [rate1, rate2, relax1, relax2, pen, h0, h2, h3, k0, k1, k2, k3]
  have pA := pen_nonneg A hm
  have pB := pen_nonneg B hm
  obtain ⟨p1, p2, p3⟩ := rate_merge1 A B a₀ m
  obtain ⟨q1, q2, q3⟩ := rate_merge2 A B b₀ m
  have e1 := rate1_eq A B m
  by_cases h1 : 0 ≤ rate1 A B m
  · by_cases h2 : 0 ≤ rate2 A B m
    · exact ⟨m, hm, rfl, by rw [max_eq_right h1], by rw [max_eq_right h2]⟩
    · refine ⟨merge2 b₀ m, merge2_nonneg b₀ hm, q3, ?_, ?_⟩
      · rw [max_eq_right h1, q1]; linarith
      · rw [q2, max_eq_left (not_le.mp h2).le]
  · by_cases h2 : 0 ≤ relax2 A B m
    · refine ⟨merge1 a₀ m, merge1_nonneg a₀ hm, p3, ?_, ?_⟩
      · rw [p1, max_eq_left (not_le.mp h1).le]
      · rw [p2]; refine max_le h2 ?_
        unfold rate2; linarith
    · obtain ⟨r1, r2, r3⟩ := rate_merge2 A B b₀ (merge1 a₀ m)
      obtain ⟨g0, g1, _, _⟩ := D_merge1 (gam_zero A B) a₀ m
      refine ⟨merge2 b₀ (merge1 a₀ m), merge2_nonneg b₀ (merge1_nonneg a₀ hm), r3.trans p3, ?_, ?_⟩
      · rw [r1, max_eq_left (not_le.mp h1).le, g0, g1]; linarith
      · rw [r2]; refine max_le le_rfl ?_
        unfold rate2; linarith [not_le.mp h2]

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
