import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddLaw

/-! # Changing the shown symbol of one letter -/

open Real Finset

noncomputable section

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

section Letter

variable {I O U X Y : Type} [Fintype I] [Fintype O] [Fintype U] [Fintype X] [Fintype Y]

/-- The output table of the input table `μ` through the channel `W`. -/
def out (W : I → O → ℝ) (μ : I → ℝ) (o : O) : ℝ := ∑ i, μ i * W i o

theorem mass_out {W : I → O → ℝ} (hW : ∀ i, ∑ o, W i o = 1) (μ : I → ℝ) :
    mass (out W μ) = mass μ := by
  simp only [mass, out]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, hW, mul_one]

theorem mass_nonneg {μ : I → ℝ} (h : ∀ i, 0 ≤ μ i) : 0 ≤ mass μ := sum_nonneg fun i _ => h i

theorem out_nonneg {W : I → O → ℝ} (hW : ∀ i o, 0 ≤ W i o) {μ : I → ℝ} (h : ∀ i, 0 ≤ μ i) (o : O) :
    0 ≤ out W μ o := sum_nonneg fun i _ => mul_nonneg (h i) (hW i o)

theorem isCoupling_out {W : I → O → ℝ} (hW : ∀ i o, 0 ≤ W i o) (hW1 : ∀ i, ∑ o, W i o = 1)
    {μ : I → ℝ} (h : ∀ i, 0 ≤ μ i) : IsCoupling (fun i o => μ i * W i o) μ (out W μ) :=
  ⟨fun i o => mul_nonneg (h i) (hW i o), fun i => by rw [← mul_sum, hW1, mul_one], fun _ => rfl⟩

theorem isCoupling_prod_left {μ : I → ℝ} (h : ∀ i, 0 ≤ μ i) {p : O → ℝ} (hp : ∀ o, 0 ≤ p o)
    (hp1 : ∑ o, p o = 1) : IsCoupling (fun i o => μ i * p o) μ fun o => mass μ * p o :=
  ⟨fun i o => mul_nonneg (h i) (hp o), fun i => by rw [← mul_sum, hp1, mul_one],
    fun o => by rw [← sum_mul]; rfl⟩

theorem isCoupling_prod_right {ν : O → ℝ} (h : ∀ o, 0 ≤ ν o) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) : IsCoupling (fun i o => p i * ν o) (fun i => mass ν * p i) ν :=
  ⟨fun i o => mul_nonneg (hp i) (h o), fun i => by rw [← mul_sum, mul_comm]; rfl,
    fun o => by rw [← sum_mul, hp1, one_mul]⟩

/-- **One letter.** The divergence grows by at most the projection cost. -/
theorem step_le {K : I → O → ℝ} (hK : IsChan K) {ρ ρ' : I → ℝ} {ν : O → ℝ}
    (hρ' : ∀ i, 0 ≤ ρ' i) (hac : ∀ i, ρ' i = 0 → ρ i = 0) (hne : ∃ A, IsCoupling A ρ ν) :
    ∑ o, rl (ν o) (out K ρ' o) ≤ ∑ i, rl (ρ i) (ρ' i) + otc K ρ ν := by
  rw [← sub_le_iff_le_add']
  refine le_otc hne fun A hA => ?_
  have hA0 (i : I) (o : O) (h : ρ' i * K i o = 0) : A i o = 0 := by
    have h1 := hac i ((mul_eq_zero.mp h).resolve_right (hK.pos i o).ne')
    exact hA.ac hK.pos i o (by rw [h1, zero_mul])
  have h1 : ∑ o, rl (ν o) (out K ρ' o) ≤ ∑ o, ∑ i, rl (A i o) (ρ' i * K i o) := by
    refine sum_le_sum fun o _ => ?_
    rw [← hA.col, out]
    exact rl_sum_le univ _ _ (fun i _ => hA.nonneg i o)
      (fun i _ => mul_nonneg (hρ' i) (hK.pos i o).le) fun i _ => hA0 i o
  have h2 : ∑ o, ∑ i, rl (A i o) (ρ' i * K i o) = cost K A ρ + ∑ i, rl (ρ i) (ρ' i) := by
    rw [sum_comm, cost, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h3 : rl (ρ i) (ρ' i) = ∑ o, A i o * log (ρ i / ρ' i) := by rw [← sum_mul, hA.row]; rfl
    rw [h3, ← sum_add_distrib]
    refine sum_congr rfl fun o _ => ?_
    rcases (hA.nonneg i o).eq_or_lt with h | h
    · simp [← h, rl]
    · have hi : 0 < ρ i := by
        rw [← hA.row]; exact sum_pos' (fun o _ => hA.nonneg i o) ⟨o, mem_univ o, h⟩
      have hi' : 0 < ρ' i := (hρ' i).lt_of_ne fun h' => hi.ne' (hac i h'.symm)
      have hk := hK.pos i o
      rw [rl, rl, ← mul_add, ← log_mul (by positivity) (by positivity)]
      congr 2
      field_simp
  linarith

/-- The mutual information of the joint table `ν` of the auxiliary and an observation with law
`q`. -/
def info (q : O → ℝ) (ν : U → O → ℝ) : ℝ := ∑ u, ∑ o, rl (ν u o) (mass (ν u) * q o)

/-- The sum of the projection costs of the posteriors, for the null channel `W` and the
alternative channel `K`. -/
def hanVal (W K : X → Y → ℝ) (ρ : U → X → ℝ) : ℝ := ∑ u, otc K (ρ u) (out W (ρ u))

theorem rl_mul_right {a b c : ℝ} (h : a ≠ 0 → b ≠ 0 ∧ c ≠ 0) :
    rl a (b * c) = rl a 1 - a * log b - a * log c := by
  rcases eq_or_ne a 0 with h0 | h0
  · simp [h0]
  · obtain ⟨hb, hc⟩ := h h0
    rw [rl, rl, log_div h0 (mul_ne_zero hb hc), log_mul hb hc, div_one]; ring

theorem info_expand {q : O → ℝ} {ν : U → O → ℝ} (hν : ∀ u o, 0 ≤ ν u o)
    (hq : ∀ o, ∑ u, ν u o = q o) :
    info q ν = ∑ u, ∑ o, rl (ν u o) 1 - ∑ u, rl (mass (ν u)) 1 - ∑ o, rl (q o) 1 := by
  have h1 (u : U) (o : O) : rl (ν u o) (mass (ν u) * q o) =
      rl (ν u o) 1 - ν u o * log (mass (ν u)) - ν u o * log (q o) := by
    refine rl_mul_right fun h => ?_
    have h0 : 0 < ν u o := (hν u o).lt_of_ne h.symm
    exact ⟨(sum_pos' (fun o _ => hν u o) ⟨o, mem_univ o, h0⟩).ne', by
      rw [← hq]; exact (sum_pos' (fun u _ => hν u o) ⟨u, mem_univ u, h0⟩).ne'⟩
  simp only [info, h1, sum_sub_distrib]
  congr 1
  · congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, rl, div_one]; rfl
  · rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    rw [← sum_mul, hq, rl, div_one]

end Letter

/-! ### Tables -/

section Tables

variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype B]

/-- Show the input. -/
def tX (p : X → ℝ) : X → X ⊕ Y ⊕ B → ℝ
  | x, .inl x' => if x = x' then p x else 0
  | _, .inr _ => 0

/-- Show the output of the channel `W`. -/
def tY (p : X → ℝ) (W : X → Y → ℝ) : X → X ⊕ Y ⊕ B → ℝ
  | x, .inr (.inl y) => p x * W x y
  | _, .inl _ => 0
  | _, .inr (.inr _) => 0

/-- Show the output of the auxiliary channel `T`. -/
def tB (p : X → ℝ) (T : X → B → ℝ) : X → X ⊕ Y ⊕ B → ℝ
  | x, .inr (.inr b) => p x * T x b
  | _, .inl _ => 0
  | _, .inr (.inl _) => 0

theorem sum_tX (p : X → ℝ) (x : X) : ∑ s, tX (Y := Y) (B := B) p x s = p x := by
  simp [Fintype.sum_sum_type, tX]

theorem sum_tY (p : X → ℝ) {W : X → Y → ℝ} (hW : ∀ x, ∑ y, W x y = 1) (x : X) :
    ∑ s, tY (B := B) p W x s = p x := by
  simp [Fintype.sum_sum_type, tY, ← mul_sum, hW]

theorem sum_tB (p : X → ℝ) {T : X → B → ℝ} (hT : ∀ x, ∑ y, T x y = 1) (x : X) :
    ∑ s, tB (Y := Y) p T x s = p x := by
  simp [Fintype.sum_sum_type, tB, ← mul_sum, hT]

theorem tX_nonneg {p : X → ℝ} (hp : ∀ x, 0 < p x) (x : X) (s) : 0 ≤ tX (Y := Y) (B := B) p x s := by
  rcases s with x' | y | b <;> simp only [tX]
  · split_ifs; exacts [(hp x).le, le_rfl]
  all_goals exact le_rfl

theorem tY_nonneg {p : X → ℝ} (hp : ∀ x, 0 < p x) {W : X → Y → ℝ} (hW : ∀ x y, 0 < W x y) (x : X)
    (s) : 0 ≤ tY (B := B) p W x s := by
  rcases s with x' | y | b <;> simp only [tY]
  exacts [le_rfl, (mul_pos (hp x) (hW x y)).le, le_rfl]

theorem tB_nonneg {p : X → ℝ} (hp : ∀ x, 0 < p x) {W : X → B → ℝ} (hW : ∀ x y, 0 < W x y) (x : X)
    (s) : 0 ≤ tB (Y := Y) p W x s := by
  rcases s with x' | y | b <;> simp only [tB]
  exacts [le_rfl, le_rfl, (mul_pos (hp x) (hW x b)).le]

theorem tY_ac {p : X → ℝ} (hp : ∀ x, 0 < p x) (W : X → Y → ℝ) {K : X → Y → ℝ}
    (hK : ∀ x y, 0 < K x y) (x : X) (s) (h : tY (B := B) p K x s = 0) : tY p W x s = 0 := by
  rcases s with x' | y | b <;> simp only [tY] at h ⊢
  exact absurd h (mul_pos (hp x) (hK x y)).ne'

theorem tB_ac {p : X → ℝ} (hp : ∀ x, 0 < p x) (W : X → B → ℝ) {K : X → B → ℝ}
    (hK : ∀ x y, 0 < K x y) (x : X) (s) (h : tB (Y := Y) p K x s = 0) : tB p W x s = 0 := by
  rcases s with x' | y | b <;> simp only [tB] at h ⊢
  exact absurd h (mul_pos (hp x) (hK x b)).ne'

variable (g g' p : X → ℝ)

theorem sum_rl_tX : ∑ s, rl (∑ x, g x * tX (Y := Y) (B := B) p x s) (∑ x, g' x * tX p x s) =
    ∑ x, rl (g x * p x) (g' x * p x) := by
  simp [Fintype.sum_sum_type, tX]

theorem sum_rl_tX_one : ∑ s, rl (∑ x, g x * tX (Y := Y) (B := B) p x s) 1 =
    ∑ x, rl (g x * p x) 1 := by
  simp [Fintype.sum_sum_type, tX]

theorem sum_rl_tY (W K : X → Y → ℝ) :
    ∑ s, rl (∑ x, g x * tY (B := B) p W x s) (∑ x, g' x * tY p K x s) =
      ∑ y, rl (out W (fun x => g x * p x) y) (out K (fun x => g' x * p x) y) := by
  simp [Fintype.sum_sum_type, tY, out, mul_assoc]

theorem sum_rl_tY_one (W : X → Y → ℝ) : ∑ s, rl (∑ x, g x * tY (B := B) p W x s) 1 =
    ∑ y, rl (out W (fun x => g x * p x) y) 1 := by
  simp [Fintype.sum_sum_type, tY, out, mul_assoc]

theorem sum_rl_tB (W K : X → B → ℝ) :
    ∑ s, rl (∑ x, g x * tB (Y := Y) p W x s) (∑ x, g' x * tB p K x s) =
      ∑ y, rl (out W (fun x => g x * p x) y) (out K (fun x => g' x * p x) y) := by
  simp [Fintype.sum_sum_type, tB, out, mul_assoc]

theorem sum_rl_tB_one (W : X → B → ℝ) : ∑ s, rl (∑ x, g x * tB (Y := Y) p W x s) 1 =
    ∑ y, rl (out W (fun x => g x * p x) y) 1 := by
  simp [Fintype.sum_sum_type, tB, out, mul_assoc]

theorem out_const (μ : X → ℝ) (r : B → ℝ) : out (fun _ => r) μ = fun b => mass μ * r b := by
  funext b; simp only [out, mass, sum_mul]

theorem out_out {T : Type} [Fintype T] (K₁ : X → T → ℝ) (K₂ : T → Y → ℝ) (μ : X → ℝ) :
    out K₂ (out K₁ μ) = out (fun x y => ∑ t, K₁ x t * K₂ t y) μ := by
  funext y
  simp only [out, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by ring

end Tables

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
