import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddMain

/-! # Binary channels: when does an independent receiver exist? -/

open Real Finset

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

section General

variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T] {W K : X → Y → ℝ} {pT : T → ℝ}
  {K₁ : X → T → ℝ} {K₂ : T → Y → ℝ}

/-- If the extension of every admissible coupling through the posterior of the receiver has the
null law of the receiver, then the two projection costs add up to at most the direct one. -/
theorem receiver_le (hK : IsChan K) (h₁ : IsChan K₁) (h₂ : IsChan K₂)
    (hW : IsChan W) (heq : ∀ x y, K x y = ∑ t, K₁ x t * K₂ t y) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (key : ∀ A, IsCoupling A μ (out W μ) → ∀ t,
      ∑ x, ∑ y, A x y * (K₁ x t * K₂ t y / K x y) = mass μ * pT t) :
    otc K₁ μ (fun t => mass μ * pT t) + otc K₂ (fun t => mass μ * pT t) (out W μ) ≤
      otc K μ (out W μ) := by
  refine le_otc ⟨_, isCoupling_out (fun i o => (hW.pos i o).le) hW.sum hμ⟩ fun A hA => ?_
  let post (x : X) (t : T) (y : Y) : ℝ := K₁ x t * K₂ t y / K x y
  have p0 (x t y) : 0 < post x t y := div_pos (mul_pos (h₁.pos x t) (h₂.pos t y)) (hK.pos x y)
  have p1 (x y) : ∑ t, post x t y = 1 := by
    simp only [post, ← sum_div]; rw [← heq, div_self (hK.pos x y).ne']
  let E (x : X) (t : T) (y : Y) : ℝ := A x y * post x t y
  let A₁ (x : X) (t : T) : ℝ := ∑ y, E x t y
  let A₂ (t : T) (y : Y) : ℝ := ∑ x, E x t y
  let L (t : T) : ℝ := mass μ * pT t
  have e0 (x t y) : 0 ≤ E x t y := mul_nonneg (hA.nonneg x y) (p0 x t y).le
  have hL (t : T) : ∑ x, ∑ y, E x t y = L t := key A hA t
  have c1 : IsCoupling A₁ μ L := ⟨fun x t => sum_nonneg fun y _ => e0 x t y, fun x => by
    simp only [A₁, E]; rw [sum_comm]; simp_rw [← mul_sum, p1, mul_one]; exact hA.row x, hL⟩
  have c2 : IsCoupling A₂ L (out W μ) := ⟨fun t y => sum_nonneg fun x _ => e0 x t y, fun t => by
    simp only [A₂]; rw [sum_comm]; exact hL t, fun y => by
    simp only [A₂, E]; rw [sum_comm]; simp_rw [← mul_sum, p1, mul_one]; exact hA.col y⟩
  refine (add_le_add (otc_le h₁ c1) (otc_le h₂ c2)).trans ?_
  -- positivity on the support
  have hpos {x t y} (h : E x t y ≠ 0) : 0 < A x y ∧ 0 < A₁ x t ∧ 0 < A₂ t y ∧ 0 < L t ∧ 0 < μ x := by
    have h0 : 0 < E x t y := (e0 x t y).lt_of_ne h.symm
    have a1 : 0 < A₁ x t := h0.trans_le (single_le_sum (fun y _ => e0 x t y) (mem_univ y))
    have a2 : 0 < A₂ t y := h0.trans_le
      (single_le_sum (f := fun x => E x t y) (fun x _ => e0 x t y) (mem_univ x))
    refine ⟨(hA.nonneg x y).lt_of_ne (left_ne_zero_of_mul h).symm, a1, a2, ?_, ?_⟩
    · rw [← c1.col t]; exact a1.trans_le (single_le_sum (f := fun x => A₁ x t) (fun x _ => c1.nonneg x t) (mem_univ x))
    · rw [← c1.row x]; exact a1.trans_le (single_le_sum (fun t _ => c1.nonneg x t) (mem_univ t))
  -- conditional mutual information is nonnegative
  have hci : 0 ≤ ∑ q : X × T × Y, rl (E q.1 q.2.1 q.2.2) (A₁ q.1 q.2.1 * A₂ q.2.1 q.2.2 / L q.2.1) := by
    have h := rl_sum_le (univ : Finset (X × T × Y)) (fun q => E q.1 q.2.1 q.2.2)
      (fun q => A₁ q.1 q.2.1 * A₂ q.2.1 q.2.2 / L q.2.1) (fun q _ => e0 _ _ _)
      (fun q _ => div_nonneg (mul_nonneg (c1.nonneg _ _) (c2.nonneg _ _)) (c2.left_nonneg _))
      fun q _ h => by
        by_contra hne
        obtain ⟨-, a1, a2, a3, -⟩ := hpos hne
        exact (div_pos (mul_pos a1 a2) a3).ne' h
    have s1 : ∑ q : X × T × Y, E q.1 q.2.1 q.2.2 = ∑ t, L t := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => hL t
    have s2 : ∑ q : X × T × Y, A₁ q.1 q.2.1 * A₂ q.2.1 q.2.2 / L q.2.1 = ∑ t, L t := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      simp_rw [← sum_div, ← mul_sum, c2.row t, ← sum_mul, c1.col t]
      rcases eq_or_ne (L t) 0 with h0 | h0
      · simp [h0]
      · field_simp
    rw [s1, s2, rl_self] at h
    exact h
  have t1 : cost K₁ A₁ μ = ∑ x, ∑ t, ∑ y, E x t y * log (A₁ x t / (μ x * K₁ x t)) := by
    simp only [cost, rl]
    exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by rw [← sum_mul]
  have t2 : cost K₂ A₂ L = ∑ x, ∑ t, ∑ y, E x t y * log (A₂ t y / (L t * K₂ t y)) := by
    simp only [cost, rl]
    rw [sum_comm (s := (univ : Finset X))]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [← sum_mul]
  have t3 : cost K A μ = ∑ x, ∑ t, ∑ y, E x t y * log (A x y / (μ x * K x y)) := by
    simp only [cost, rl]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by simp only [E]; rw [← sum_mul, ← mul_sum, p1, mul_one]
  rw [Fintype.sum_prod_type] at hci
  simp_rw [Fintype.sum_prod_type] at hci
  rw [t1, t2, t3, ← sub_nonneg]
  refine hci.trans (le_of_eq ?_)
  simp_rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun t _ => sum_congr rfl fun y _ => ?_
  rcases eq_or_ne (E x t y) 0 with h | h
  · simp [h]
  · obtain ⟨a0, a1, a2, a3, a4⟩ := hpos h
    have k0 := hK.pos x y
    have k1 := h₁.pos x t
    have k2 := h₂.pos t y
    have hE : E x t y = A x y * (K₁ x t * K₂ t y / K x y) := rfl
    rw [rl, log_div h (by positivity), log_div (mul_pos a1 a2).ne' a3.ne', log_mul a1.ne' a2.ne',
      log_div a1.ne' (mul_pos a4 k1).ne', log_div a2.ne' (mul_pos a3 k2).ne',
      log_div a0.ne' (mul_pos a4 k0).ne', log_mul a4.ne' k1.ne', log_mul a3.ne' k2.ne',
      log_mul a4.ne' k0.ne']
    have : log (E x t y) = log (A x y) + (log (K₁ x t) + log (K₂ t y) - log (K x y)) := by
      rw [hE, log_mul a0.ne' (by positivity), log_div (mul_pos k1 k2).ne' k0.ne',
        log_mul k1.ne' k2.ne']
    rw [this]; ring

/-- Relabelling the observation. -/
theorem otc_relabel (σ : Y ≃ Y) (μ : X → ℝ) (ν : Y → ℝ) :
    otc (fun x y => K x (σ y)) μ (fun y => ν (σ y)) = otc K μ ν := by
  have hc (K : X → Y → ℝ) (σ : Y ≃ Y) (A : X → Y → ℝ) :
      cost (fun x y => K x (σ y)) (fun x y => A x (σ y)) μ = cost K A μ :=
    sum_congr rfl fun x _ => σ.sum_comp fun y => rl (A x y) (μ x * K x y)
  have hi (σ : Y ≃ Y) (ν : Y → ℝ) {A : X → Y → ℝ} (h : IsCoupling A μ ν) :
      IsCoupling (fun x y => A x (σ y)) μ (fun y => ν (σ y)) :=
    ⟨fun x y => h.nonneg _ _, fun x => by rw [← h.row x]; exact σ.sum_comp fun y => A x y,
      fun y => h.col _⟩
  unfold otc
  congr 1
  ext c
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun x y => A x (σ.symm y), by simpa using hi σ.symm _ hA, ?_⟩
    rw [← hc K σ]; simp
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, hi σ ν hA, hc K σ A⟩

theorem ClassO.relabel (σ : Y ≃ Y) (h : ClassO (fun x y => W x (σ y)) (fun x y => K x (σ y))) :
    ClassO W K := by
  obtain ⟨B, hB, pT, K₁, K₂, h⟩ := h
  refine ⟨B, hB, pT, K₁, fun t y => K₂ t (σ.symm y), h.pos, h.sum, h.chan₁,
    ⟨fun t y => h.chan₂.pos _ _, fun t => by
      rw [← h.chan₂.sum t]; exact σ.symm.sum_comp fun y => K₂ t y⟩, fun x y => ?_, fun μ hμ => ?_⟩
  · have := h.eq x (σ.symm y); simpa using this
  · have h1 := h.le μ hμ
    have h2 : out (fun x y => W x (σ y)) μ = fun y => out W μ (σ y) := rfl
    rw [h2, otc_relabel (K := K) σ μ (out W μ)] at h1
    have h3 := otc_relabel (K := fun t y => K₂ t (σ.symm y)) σ (fun t => mass μ * pT t) (out W μ)
    simp only [Equiv.symm_apply_apply] at h3
    rwa [← h3]

end General

/-- The two roots of a quadratic that is positive on the unit interval. -/
theorem exists_roots {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) (h1 : 0 < C + B - A) :
    ∃ r s : ℝ, r < 0 ∧ 1 < s ∧ A * (r + s) = B ∧ A * (r * s) = -C := by
  have hd : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  let q := √(B ^ 2 + 4 * A * C)
  have hq : q ^ 2 = B ^ 2 + 4 * A * C := sq_sqrt hd
  have q0 : 0 ≤ q := sqrt_nonneg _
  have h2 : B < q := lt_sqrt_of_sq_lt (by nlinarith [mul_pos hA hC])
  have h3 : 2 * A - B < q := lt_sqrt_of_sq_lt (by nlinarith)
  refine ⟨(B - q) / (2 * A), (B + q) / (2 * A), div_neg_of_neg_of_pos (by linarith) (by linarith),
    ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · field_simp; ring
  · field_simp; nlinarith

/-- The channel with `P(1 | x) = f x`. -/
def bch {X : Type} (f : X → ℝ) (x : X) (y : Bool) : ℝ := if y then f x else 1 - f x

theorem isChan_bch {X : Type} {f : X → ℝ} (h0 : ∀ x, 0 < f x) (h1 : ∀ x, f x < 1) :
    IsChan (bch f) :=
  ⟨fun x y => by cases y <;> simp [bch, h0, h1], fun x => by simp [bch]⟩

theorem eq_bch {X : Type} {W : X → Bool → ℝ} (h : IsChan W) : W = bch fun x => W x true := by
  funext x y
  have := h.sum x
  rw [Fintype.sum_bool] at this
  cases y <;> simp [bch]; linarith

/-- **Opposite dependence.** A binary pair with equal marginals and opposite signs of the
dependence has an independent receiver. -/
theorem classO_binary {p : Bool → ℝ} {w k : Bool → ℝ} (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (w0 : ∀ x, 0 < w x) (w1 : ∀ x, w x < 1) (k0 : ∀ x, 0 < k x) (k1 : ∀ x, k x < 1)
    (hm : ∑ x, p x * w x = ∑ x, p x * k x) (hc : w true < w false) (hd : k false < k true) :
    ClassO (bch w) (bch k) := by
  obtain ⟨c, hcd⟩ : ∃ c, c = w true - w false := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = k true - k false := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, b = k false := ⟨_, rfl⟩
  have hc' : c < 0 := by linarith
  have hd' : 0 < d := by linarith
  have hb0 : 0 < b := by rw [hbb]; exact k0 _
  have hb1 : b < 1 := by rw [hbb]; exact k1 _
  have hbd : b + d = k true := by linarith
  have hbd0 := k0 true
  have hbd1 := k1 true
  rw [← hbd] at hbd0 hbd1
  obtain ⟨r, s, hr, hs, e1, e2⟩ := exists_roots (A := d * (d - c)) (B := d * (1 - 2 * b - c))
    (C := b * (1 - b)) (mul_pos hd' (by linarith)) (mul_pos hb0 (by linarith)) (by nlinarith)
  have hl : 0 < s - r := by linarith
  have root {q : ℝ} (hq : (q - r) * (s - q) = 0) :
      (b + d * q) * (1 - (b + d * q)) = c * d * (q * (1 - q)) := by
    have : d * (d - c) * ((q - r) * (s - q)) = 0 := by rw [hq, mul_zero]
    linear_combination this - q * e1 + e2
  have inn {q : ℝ} (hq : (q - r) * (s - q) = 0) (hq' : q * (1 - q) < 0) :
      0 < b + d * q ∧ b + d * q < 1 := by
    have h1 : 0 < (b + d * q) * (1 - (b + d * q)) := by
      rw [root hq]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hc' hd') hq'
    constructor <;> by_contra hne <;> push Not at hne <;> nlinarith
  have hr2 := inn (q := r) (by ring) (by nlinarith)
  have hs2 := inn (q := s) (by ring) (by nlinarith)
  let x' (x : Bool) : ℝ := if x then 1 else 0
  let f₁ (x : Bool) : ℝ := (x' x - r) / (s - r)
  let f₂ (t : Bool) : ℝ := b + d * if t then s else r
  let θ := (p true - r) / (s - r)
  have hpt : p true < 1 := by
    have := hp false; rw [Fintype.sum_bool] at hp1; linarith
  have x0 (x) : 0 ≤ x' x := by cases x <;> simp [x']
  have x1 (x) : x' x ≤ 1 := by cases x <;> simp [x']
  have hf₁ (x) : 0 < f₁ x ∧ f₁ x < 1 :=
    ⟨div_pos (by have := x0 x; linarith) hl, (div_lt_one hl).mpr (by have := x1 x; linarith)⟩
  have hf₂ (t) : 0 < f₂ t ∧ f₂ t < 1 := by cases t <;> simpa [f₂]
  have hθ : 0 < θ ∧ θ < 1 :=
    ⟨div_pos (by have := hp true; linarith) hl, (div_lt_one hl).mpr (by linarith)⟩
  have ch₁ := isChan_bch (fun x => (hf₁ x).1) fun x => (hf₁ x).2
  have ch₂ := isChan_bch (fun x => (hf₂ x).1) fun x => (hf₂ x).2
  have chK := isChan_bch k0 k1
  have chW := isChan_bch w0 w1
  have hk (x) : k x = b + d * x' x := by cases x <;> simp [x'] <;> linarith
  have hw (x) : w x = w false + c * x' x := by cases x <;> simp [x'] <;> linarith
  have heq (x y) : bch k x y = ∑ t, bch f₁ x t * bch f₂ t y := by
    rw [Fintype.sum_bool]
    have : k x = f₁ x * f₂ true + (1 - f₁ x) * f₂ false := by
      rw [hk]; simp only [f₁, f₂, if_true]; simp; field_simp; ring
    cases y
    · simp only [bch, if_true]; simp; rw [this]; ring
    · simp only [bch, if_true]; simp; rw [this]
  -- the posterior of the receiver is affine
  have post (x y) : bch f₁ x true * bch f₂ true y / bch k x y =
      ((x' y - c * x' x - b) / (d - c) - r) / (s - r) := by
    have hdc : d - c ≠ 0 := by linarith
    rw [div_eq_div_iff (chK.pos x y).ne' hl.ne']
    have h3 : bch f₁ x true * (s - r) = x' x - r := by simp [bch, f₁, hl.ne']
    have h4 : (x' x - r) * bch f₂ true y =
        ((x' y - c * x' x - b) / (d - c) - r) * bch k x y := by
      rw [div_sub' hdc, div_mul_eq_mul_div, eq_div_iff hdc]
      have hx : x' x * x' x = x' x := by cases x <;> simp [x']
      have q1 : bch f₂ true true = b + d * s := by simp [bch, f₂]
      have q0 : bch f₂ true false = 1 - (b + d * s) := by simp [bch, f₂]
      have q1' : bch k x true = b + d * x' x := by rw [← hk]; simp [bch]
      have q0' : bch k x false = 1 - (b + d * x' x) := by rw [← hk]; simp [bch]
      have y1 : x' true = 1 := by simp [x']
      have y0 : x' false = 0 := by simp [x']
      generalize x' x = z at *
      refine mul_left_cancel₀ hd'.ne' ?_
      cases y
      · rw [q0, q0', y0]
        linear_combination (-1 : ℝ) * (d * z) * e1 + d * e2 - (c * d * d) * hx
      · rw [q1, q1', y1]
        linear_combination (d * z) * e1 - d * e2 + (c * d * d) * hx
    calc bch f₁ x true * bch f₂ true y * (s - r) = bch f₁ x true * (s - r) * bch f₂ true y := by ring
      _ = _ := by rw [h3, h4]
  refine ⟨Bool, inferInstance, fun t => if t then θ else 1 - θ, bch f₁, bch f₂,
    fun t => by cases t <;> simp [hθ.1, hθ.2], by simp, ch₁, ch₂, heq, fun μ hμ =>
      receiver_le chK ch₁ ch₂ chW heq hμ fun A hA => ?_⟩
  have h1 : ∑ x, ∑ y, A x y * (bch f₁ x true * bch f₂ true y / bch k x y) = mass μ * θ := by
    simp_rw [post]
    have r1 := hA.row true
    have r0 := hA.row false
    have c1 := hA.col true
    simp only [Fintype.sum_bool, out, bch, mass, if_true] at r1 r0 c1 hp1 hm ⊢
    have hdc : d - c ≠ 0 := by linarith
    have hpf : p false = 1 - p true := by linarith
    have hwb : w false - b = (d - c) * p true := by
      rw [hw true, hw false, hk true, hk false, hpf] at hm
      simp only [x', if_true] at hm; simp at hm
      linear_combination hm
    have e : (((1 : ℝ) - c * 1 - b) / (d - c) - r) * A true true + ((0 - c * 1 - b) / (d - c) - r) * A true false +
        (((1 - c * 0 - b) / (d - c) - r) * A false true + ((0 - c * 0 - b) / (d - c) - r) * A false false) =
        (μ true + μ false) * (p true - r) := by
      have hA1 : A false true = μ true * w true + μ false * w false - A true true := by linarith
      have hA2 : A true false = μ true - A true true := by linarith
      have hA3 : A false false = μ false - A false true := by linarith
      have hwt : w true = w false + c := by linarith
      have hwf : w false = b + (d - c) * p true := by linarith
      rw [hA3, hA2, hA1, hwt, hwf]
      field_simp
      ring
    simp only [x', θ, if_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← mul_div_assoc (μ true + μ false), ← e]
    ring
  intro t
  cases t
  · have h2 : ∀ x y, bch f₁ x false * bch f₂ false y / bch k x y =
        1 - bch f₁ x true * bch f₂ true y / bch k x y := fun x y => by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (chK.pos x y).ne', heq x y,
        Fintype.sum_bool]; ring
    simp_rw [h2, mul_sub, mul_one, sum_sub_distrib, hA.row]
    rw [h1]; simp [mass]; ring
  · simpa using h1

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
