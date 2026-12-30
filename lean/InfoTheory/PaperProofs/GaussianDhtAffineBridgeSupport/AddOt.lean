import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators

/-! # Finite divergences and the fixed-marginal projection

All divergences are in nats. Tables are nonnegative functions on finite sets; they need not have
total mass one. -/

open Real Finset

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-- One term of a divergence. -/
def rl (a b : ℝ) : ℝ := a * log (a / b)

@[simp] theorem rl_zero_left (b : ℝ) : rl 0 b = 0 := by simp [rl]

theorem rl_self (a : ℝ) : rl a a = 0 := by
  rcases eq_or_ne a 0 with h | h <;> simp [rl, h]

theorem rl_lower {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hc : 0 < c) :
    a * log c + a - c * b ≤ rl a b := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp only [zero_mul, zero_add, rl_zero_left]; nlinarith
  · have hb' : 0 < b := hb.lt_of_ne fun h' => h.ne' (hab h'.symm)
    have h1 := log_le_sub_one_of_pos (show 0 < c * b / a by positivity)
    rw [log_div (by positivity) h.ne', log_mul hc.ne' hb'.ne'] at h1
    rw [rl, log_div h.ne' hb'.ne']
    have h2 := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : a * (c * b / a - 1) = c * b - a := by field_simp
    rw [h3] at h2
    linarith

/-- The log-sum inequality. -/
theorem rl_sum_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    rl (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, rl (a i) (b i) := by
  rcases (sum_nonneg ha).eq_or_lt with h | h
  · rw [← h, rl_zero_left]
    refine sum_nonneg fun i hi => ?_
    rw [(sum_eq_zero_iff_of_nonneg ha).mp h.symm i hi, rl_zero_left]
  · have hB : 0 < ∑ i ∈ s, b i := by
      refine (sum_nonneg hb).lt_of_ne fun h' => h.ne' ?_
      exact sum_eq_zero fun i hi => hab i hi ((sum_eq_zero_iff_of_nonneg hb).mp h'.symm i hi)
    have h1 := sum_le_sum fun i hi => rl_lower (ha i hi) (hb i hi) (hab i hi) (div_pos h hB)
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, div_mul_cancel₀ _ hB.ne'] at h1
    rw [rl]
    linarith

theorem rl_smul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) : rl (c * a) (c * b) = c * rl a b := by
  rw [rl, rl, mul_div_mul_left _ _ hc, mul_assoc]

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `A` is a joint table with marginals `μ` and `ν`. -/
structure IsCoupling (A : X → Y → ℝ) (μ : X → ℝ) (ν : Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y = μ x
  col : ∀ y, ∑ x, A x y = ν y

/-- The divergence of `A` from the input `μ` followed by the channel `K`. -/
def cost (K : X → Y → ℝ) (A : X → Y → ℝ) (μ : X → ℝ) : ℝ := ∑ x, ∑ y, rl (A x y) (μ x * K x y)

/-- The smallest divergence from `μ K` among the joint tables with marginals `μ` and `ν`. -/
def otc (K : X → Y → ℝ) (μ : X → ℝ) (ν : Y → ℝ) : ℝ :=
  sInf {c | ∃ A, IsCoupling A μ ν ∧ cost K A μ = c}

/-- A strictly positive channel. -/
structure IsChan (K : X → Y → ℝ) : Prop where
  pos : ∀ x y, 0 < K x y
  sum : ∀ x, ∑ y, K x y = 1

theorem IsCoupling.left_nonneg {A : X → Y → ℝ} {μ : X → ℝ} {ν : Y → ℝ} (h : IsCoupling A μ ν)
    (x : X) : 0 ≤ μ x := by rw [← h.row]; exact sum_nonneg fun y _ => h.nonneg x y

theorem IsCoupling.ac {A : X → Y → ℝ} {μ : X → ℝ} {ν : Y → ℝ} (h : IsCoupling A μ ν)
    {K : X → Y → ℝ} (hK : ∀ x y, 0 < K x y) (x : X) (y : Y) (h0 : μ x * K x y = 0) : A x y = 0 := by
  have h1 : μ x = 0 := (mul_eq_zero.mp h0).resolve_right (hK x y).ne'
  rw [← h.row] at h1
  exact (sum_eq_zero_iff_of_nonneg fun y _ => h.nonneg x y).mp h1 y (mem_univ y)

theorem IsCoupling.cost_nonneg {A : X → Y → ℝ} {μ : X → ℝ} {ν : Y → ℝ} (h : IsCoupling A μ ν)
    {K : X → Y → ℝ} (hK : IsChan K) : 0 ≤ cost K A μ := by
  refine sum_nonneg fun x _ => ?_
  have h1 := rl_sum_le univ (A x) (fun y => μ x * K x y) (fun y _ => h.nonneg x y)
    (fun y _ => mul_nonneg (h.left_nonneg x) (hK.pos x y).le) fun y _ => h.ac hK.pos x y
  rwa [h.row, ← mul_sum, hK.sum, mul_one, rl_self] at h1

variable {K : X → Y → ℝ}

theorem otc_bddBelow (hK : IsChan K) (μ : X → ℝ) (ν : Y → ℝ) :
    BddBelow {c | ∃ A, IsCoupling A μ ν ∧ cost K A μ = c} :=
  ⟨0, by rintro _ ⟨A, hA, rfl⟩; exact hA.cost_nonneg hK⟩

theorem otc_le (hK : IsChan K) {A : X → Y → ℝ} {μ : X → ℝ} {ν : Y → ℝ} (h : IsCoupling A μ ν) :
    otc K μ ν ≤ cost K A μ := csInf_le (otc_bddBelow hK μ ν) ⟨A, h, rfl⟩

theorem le_otc {μ : X → ℝ} {ν : Y → ℝ} (hne : ∃ A, IsCoupling A μ ν) {c : ℝ}
    (h : ∀ A, IsCoupling A μ ν → c ≤ cost K A μ) : c ≤ otc K μ ν := by
  obtain ⟨A, hA⟩ := hne
  exact le_csInf ⟨_, A, hA, rfl⟩ (by rintro _ ⟨B, hB, rfl⟩; exact h B hB)

theorem otc_nonneg (hK : IsChan K) {μ : X → ℝ} {ν : Y → ℝ} (hne : ∃ A, IsCoupling A μ ν) :
    0 ≤ otc K μ ν := le_otc hne fun _ hA => hA.cost_nonneg hK

theorem exists_cost_lt {μ : X → ℝ} {ν : Y → ℝ} (hne : ∃ A, IsCoupling A μ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ A, IsCoupling A μ ν ∧ cost K A μ < otc K μ ν + ε := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨_, ⟨B, hB, rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := {c | ∃ A, IsCoupling A μ ν ∧
    cost K A μ = c}) ⟨_, A, hA, rfl⟩ (lt_add_of_pos_right (otc K μ ν) hε)
  exact ⟨B, hB, h⟩

theorem IsCoupling.smul {A : X → Y → ℝ} {μ : X → ℝ} {ν : Y → ℝ} (h : IsCoupling A μ ν) {c : ℝ}
    (hc : 0 ≤ c) : IsCoupling (fun x y => c * A x y) (fun x => c * μ x) fun y => c * ν y :=
  ⟨fun x y => mul_nonneg hc (h.nonneg x y), fun x => by rw [← mul_sum, h.row],
    fun y => by rw [← mul_sum, h.col]⟩

theorem cost_smul (A : X → Y → ℝ) (μ : X → ℝ) (c : ℝ) :
    cost K (fun x y => c * A x y) (fun x => c * μ x) = c * cost K A μ := by
  rcases eq_or_ne c 0 with h | h
  · simp [h, cost]
  · simp only [cost, mul_sum, ← rl_smul h, mul_assoc]

theorem IsCoupling.sum {ι : Type*} (s : Finset ι) {A : ι → X → Y → ℝ} {μ : ι → X → ℝ}
    {ν : ι → Y → ℝ} (h : ∀ i ∈ s, IsCoupling (A i) (μ i) (ν i)) :
    IsCoupling (fun x y => ∑ i ∈ s, A i x y) (fun x => ∑ i ∈ s, μ i x) fun y => ∑ i ∈ s, ν i y :=
  ⟨fun x y => sum_nonneg fun i hi => (h i hi).nonneg x y,
    fun x => by rw [sum_comm]; exact sum_congr rfl fun i hi => (h i hi).row x,
    fun y => by rw [sum_comm]; exact sum_congr rfl fun i hi => (h i hi).col y⟩

/-- The projection is subadditive, hence convex after normalization. -/
theorem otc_sum_le (hK : IsChan K) {ι : Type*} (s : Finset ι) {μ : ι → X → ℝ} {ν : ι → Y → ℝ}
    (hne : ∀ i ∈ s, ∃ A, IsCoupling A (μ i) (ν i)) :
    otc K (fun x => ∑ i ∈ s, μ i x) (fun y => ∑ i ∈ s, ν i y) ≤ ∑ i ∈ s, otc K (μ i) (ν i) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (#s + 1) := by positivity
  choose! A hA hc using fun i hi => exists_cost_lt (K := K) (hne i hi) hδ
  refine (otc_le hK (IsCoupling.sum s hA)).trans ?_
  have h1 : cost K (fun x y => ∑ i ∈ s, A i x y) (fun x => ∑ i ∈ s, μ i x) ≤
      ∑ i ∈ s, cost K (A i) (μ i) := by
    simp only [cost]
    rw [sum_comm (s := s)]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm (s := s)]
    refine sum_le_sum fun y _ => ?_
    rw [sum_mul]
    exact rl_sum_le s _ _ (fun i hi => (hA i hi).nonneg x y)
      (fun i hi => mul_nonneg ((hA i hi).left_nonneg x) (hK.pos x y).le)
      fun i hi => (hA i hi).ac hK.pos x y
  have h2 := sum_le_sum (s := s) fun i hi => (hc i hi).le
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h2
  have h3 : (#s : ℝ) * (ε / (#s + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem otc_smul (hK : IsChan K) {μ : X → ℝ} {ν : Y → ℝ} (hne : ∃ A, IsCoupling A μ ν) {c : ℝ}
    (hc : 0 ≤ c) : otc K (fun x => c * μ x) (fun y => c * ν y) = c * otc K μ ν := by
  have key : ∀ {c : ℝ}, 0 < c → ∀ {μ : X → ℝ} {ν : Y → ℝ}, (∃ A, IsCoupling A μ ν) →
      otc K (fun x => c * μ x) (fun y => c * ν y) ≤ c * otc K μ ν := by
    intro c hc μ ν hne
    rw [mul_comm c (otc K μ ν), ← div_le_iff₀ hc]
    refine le_otc hne fun A hA => ?_
    rw [div_le_iff₀ hc, mul_comm, ← cost_smul]
    exact otc_le hK (hA.smul hc.le)
  rcases hc.eq_or_lt with rfl | hc
  · have h0 : IsCoupling (fun (_ : X) (_ : Y) => (0 : ℝ)) (fun _ => 0) fun _ => 0 :=
      ⟨fun _ _ => le_rfl, by simp, by simp⟩
    simp only [zero_mul]
    refine le_antisymm ((otc_le hK h0).trans (by simp [cost])) (otc_nonneg hK ⟨_, h0⟩)
  · refine le_antisymm (key hc hne) ?_
    obtain ⟨A, hA⟩ := hne
    have h := key (inv_pos.mpr hc) ⟨_, hA.smul hc.le⟩
    simp only [inv_mul_cancel_left₀ hc.ne'] at h
    rw [mul_comm, ← le_div_iff₀ hc, div_eq_inv_mul]
    exact h

/-- Convexity under a stochastic mixture of posteriors. -/
theorem otc_mix_le (hK : IsChan K) {U V : Type*} [Fintype U] [Fintype V] {G : U → V → ℝ}
    (hG : ∀ u v, 0 ≤ G u v) (hG1 : ∀ u, ∑ v, G u v = 1) {μ : U → X → ℝ} {ν : U → Y → ℝ}
    (hne : ∀ u, ∃ A, IsCoupling A (μ u) (ν u)) :
    ∑ v, otc K (fun x => ∑ u, G u v * μ u x) (fun y => ∑ u, G u v * ν u y) ≤
      ∑ u, otc K (μ u) (ν u) := by
  have h (v : V) := otc_sum_le hK univ (μ := fun u x => G u v * μ u x)
    (ν := fun u y => G u v * ν u y) fun u _ => by
      obtain ⟨A, hA⟩ := hne u; exact ⟨_, hA.smul (hG u v)⟩
  refine (sum_le_sum fun v _ => h v).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  simp_rw [otc_smul hK (hne u) (hG u _)]
  rw [← sum_mul, hG1, one_mul]

/-- The mass of a table. -/
def mass (μ : X → ℝ) : ℝ := ∑ x, μ x

/-- Minus the conditional entropy of one posterior. -/
def nent (ν : Y → ℝ) : ℝ := ∑ y, rl (ν y) (mass ν)

theorem IsCoupling.mass_eq {A : X → Y → ℝ} {μ : X → ℝ} {ν : Y → ℝ} (h : IsCoupling A μ ν) :
    mass μ = mass ν := by
  simp only [mass, ← h.row, ← h.col]; exact sum_comm

theorem cost_sub_nent {T : Type*} [Fintype T] {K₂ : T → Y → ℝ} (hK : ∀ t y, 0 < K₂ t y)
    {pT : T → ℝ} (hT : ∀ t, 0 < pT t) {ν : Y → ℝ} {A : T → Y → ℝ}
    (hA : IsCoupling A (fun t => mass ν * pT t) ν) :
    cost K₂ A (fun t => mass ν * pT t) - nent ν = ∑ t, ∑ y, rl (A t y) (pT t * K₂ t y * ν y) := by
  have h1 : nent ν = ∑ t, ∑ y, A t y * log (ν y / mass ν) := by
    rw [sum_comm]
    simp_rw [← sum_mul, hA.col]
    rfl
  rw [h1, cost, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases (hA.nonneg t y).eq_or_lt with h | h
  · simp [← h, rl]
  · have hν : 0 < ν y := by
      rw [← hA.col]; exact sum_pos' (fun t _ => hA.nonneg t y) ⟨t, mem_univ t, h⟩
    have hm : 0 < mass ν := by
      have h2 : 0 < mass ν * pT t := by
        rw [← hA.row]; exact sum_pos' (fun y _ => hA.nonneg t y) ⟨y, mem_univ y, h⟩
      exact pos_of_mul_pos_left h2 (hT t).le
    have hp := hT t
    have hk := hK t y
    rw [rl, rl, ← mul_sub, ← log_div (by positivity) (by positivity)]
    congr 2
    field_simp

/-- The projection cost of the second hop minus the conditional output entropy is still
subadditive: this is the convexity that a receiver with a fixed input law provides. -/
theorem otc_sub_nent_mix_le {T : Type*} [Fintype T] {K₂ : T → Y → ℝ} (hK : IsChan K₂) {pT : T → ℝ}
    (hT : ∀ t, 0 < pT t) {U V : Type*} [Fintype U] [Fintype V] {G : U → V → ℝ}
    (hG : ∀ u v, 0 ≤ G u v) (hG1 : ∀ u, ∑ v, G u v = 1) {ν : U → Y → ℝ}
    (hne : ∀ u, ∃ A, IsCoupling A (fun t => mass (ν u) * pT t) (ν u)) :
    ∑ v, (otc K₂ (fun t => mass (fun y => ∑ u, G u v * ν u y) * pT t)
        (fun y => ∑ u, G u v * ν u y) - nent (fun y => ∑ u, G u v * ν u y)) ≤
      ∑ u, (otc K₂ (fun t => mass (ν u) * pT t) (ν u) - nent (ν u)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (Fintype.card U + 1) := by positivity
  choose A hA hc using fun u => exists_cost_lt (K := K₂) (hne u) hδ
  have hν (u : U) (y : Y) : 0 ≤ ν u y := by
    rw [← (hA u).col]; exact sum_nonneg fun t _ => (hA u).nonneg t y
  have hmix (v : V) : IsCoupling (fun t y => ∑ u, G u v * A u t y)
      (fun t => mass (fun y => ∑ u, G u v * ν u y) * pT t) (fun y => ∑ u, G u v * ν u y) := by
    have h := IsCoupling.sum univ fun u (_ : u ∈ univ) => (hA u).smul (hG u v)
    have h2 : (fun t => mass (fun y => ∑ u, G u v * ν u y) * pT t) =
        fun t => ∑ u, G u v * (mass (ν u) * pT t) := by
      funext t
      simp only [mass]
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [← mul_sum]; ring
    rw [h2]; exact h
  have h1 (v : V) : otc K₂ (fun t => mass (fun y => ∑ u, G u v * ν u y) * pT t)
      (fun y => ∑ u, G u v * ν u y) - nent (fun y => ∑ u, G u v * ν u y) ≤
      ∑ u, G u v * (cost K₂ (A u) (fun t => mass (ν u) * pT t) - nent (ν u)) := by
    refine (sub_le_sub_right (otc_le hK (hmix v)) _).trans ?_
    rw [cost_sub_nent hK.pos hT (hmix v)]
    simp_rw [cost_sub_nent hK.pos hT (hA _), mul_sum]
    rw [sum_comm (s := univ (α := U))]
    refine sum_le_sum fun t _ => ?_
    rw [sum_comm (s := univ (α := U))]
    refine sum_le_sum fun y _ => ?_
    refine (rl_sum_le univ (fun u => G u v * A u t y) (fun u => pT t * K₂ t y * (G u v * ν u y))
      (fun u _ => mul_nonneg (hG u v) ((hA u).nonneg t y)) (fun u _ => mul_nonneg
        (mul_nonneg (hT t).le (hK.pos t y).le) (mul_nonneg (hG u v) (hν u y))) fun u _ h => ?_).trans
      (sum_le_sum fun u _ => ?_)
    · rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
        (mul_pos (hT t) (hK.pos t y)).ne') with h | h3
      · rw [h, zero_mul]
      · rw [← (hA u).col] at h3
        rw [(sum_eq_zero_iff_of_nonneg fun t _ => (hA u).nonneg t y).mp h3 t (mem_univ t), mul_zero]
    · rcases eq_or_ne (G u v) 0 with h | h
      · simp [h]
      · rw [mul_left_comm, rl_smul h]
  refine (sum_le_sum fun v _ => h1 v).trans ?_
  rw [sum_comm]
  simp_rw [← sum_mul, hG1, one_mul]
  have h2 := sum_le_sum fun u (_ : u ∈ univ) => (hc u).le
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 : (Fintype.card U : ℝ) * (ε / (Fintype.card U + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
