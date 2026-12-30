import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddStep

/-! # Moving one letter inside the block law -/

open Real Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {J : Type} [Fintype J] [DecidableEq J] {X Y M : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype M] {B : J → Type} [∀ j, Fintype (B j)]

/-- The auxiliary of letter `j`: the message and the shown symbols of the other letters. -/
abbrev Aux (M X Y : Type) (B : J → Type) (j : J) : Type :=
  M × (∀ i : {i // i ≠ j}, X ⊕ Y ⊕ B i)

/-- The joint law of the auxiliary and the input of letter `j`. -/
def rho (enc : (J → X) → M → ℝ) (τ : ∀ j, X → X ⊕ Y ⊕ B j → ℝ) (p : J → X → ℝ) (j : J)
    (u : Aux M X Y B j) (x : X) : ℝ := side enc τ j u.1 u.2 x * p j x

theorem rho_fun (enc : (J → X) → M → ℝ) (τ : ∀ j, X → X ⊕ Y ⊕ B j → ℝ) (p : J → X → ℝ) (j : J)
    (u : Aux M X Y B j) : rho enc τ p j u = fun x => side enc τ j u.1 u.2 x * p j x := rfl

/-- The standing conditions on the encoder, the inputs and the tables. -/
structure Good (enc : (J → X) → M → ℝ) (p : J → X → ℝ) (τ : ∀ j, X → X ⊕ Y ⊕ B j → ℝ) : Prop where
  enc_nonneg : ∀ x m, 0 ≤ enc x m
  enc_sum : ∀ x, ∑ m, enc x m = 1
  p_pos : ∀ j x, 0 < p j x
  p_sum : ∀ j, ∑ x, p j x = 1
  nonneg : ∀ j x s, 0 ≤ τ j x s
  sum : ∀ j x, ∑ s, τ j x s = p j x

variable {enc : (J → X) → M → ℝ} {p : J → X → ℝ} {τ τ' : ∀ j, X → X ⊕ Y ⊕ B j → ℝ}

theorem Good.rho_nonneg (h : Good enc p τ) (j : J) (u : Aux M X Y B j) (x : X) :
    0 ≤ rho enc τ p j u x :=
  mul_nonneg (side_nonneg h.enc_nonneg h.nonneg _ _ _ _) (h.p_pos _ _).le

theorem Good.sum_rho (h : Good enc p τ) (j : J) (x : X) : ∑ u, rho enc τ p j u x = p j x := by
  simp only [rho]
  rw [← sum_mul, Fintype.sum_prod_type, sum_side h.enc_sum h.sum h.p_sum, one_mul]

theorem Good.sum_mass_rho (h : Good enc p τ) (j : J) : ∑ u, mass (rho enc τ p j u) = 1 := by
  simp only [mass]
  rw [sum_comm]
  simp_rw [h.sum_rho, h.p_sum]

theorem klw_rho (j : J) (enc : (J → X) → M → ℝ) (τ τ' : ∀ j, X → X ⊕ Y ⊕ B j → ℝ) :
    klw enc τ τ' = ∑ u : Aux M X Y B j, ∑ s, rl (∑ x, side enc τ j u.1 u.2 x * τ j x s)
      (∑ x, side enc τ' j u.1 u.2 x * τ' j x s) := by
  rw [klw_split j, Fintype.sum_prod_type]

theorem nh_rho (j : J) (enc : (J → X) → M → ℝ) (τ : ∀ j, X → X ⊕ Y ⊕ B j → ℝ) :
    nh enc τ = ∑ u : Aux M X Y B j, ∑ s, rl (∑ x, side enc τ j u.1 u.2 x * τ j x s) 1 := by
  rw [nh_split j, Fintype.sum_prod_type]

theorem rho_ac (h' : Good enc p τ') (hac : ∀ j x s, τ' j x s = 0 → τ j x s = 0) (j : J)
    (u : Aux M X Y B j) (x : X) (h0 : rho enc τ' p j u x = 0) : rho enc τ p j u x = 0 := by
  rw [rho, side_ac h'.enc_nonneg h'.nonneg hac j u.1 u.2 x
    ((mul_eq_zero.mp h0).resolve_right (h'.p_pos j x).ne'), zero_mul]

/-- Replace a shown input by the channel output. -/
theorem klw_XY (h : Good enc p τ) (h' : Good enc p τ')
    (hac : ∀ j x s, τ' j x s = 0 → τ j x s = 0) {j : J} (hj : τ j = tX (p j)) (hj' : τ' j = tX (p j))
    {W K : X → Y → ℝ} (hW : IsChan W) (hK : IsChan K) :
    klw enc (update τ j (tY (p j) W)) (update τ' j (tY (p j) K)) ≤
      klw enc τ τ' + hanVal W K (rho enc τ p j) := by
  rw [klw_rho j, klw_rho j enc τ τ', hanVal, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  simp only [side_update, update_self, hj, hj']
  rw [sum_rl_tY, sum_rl_tX]
  exact step_le hK (ρ := rho enc τ p j u) (ρ' := rho enc τ' p j u) (h'.rho_nonneg j u)
    (rho_ac h' hac j u) ⟨_, isCoupling_out (fun i o => (hW.pos i o).le) hW.sum (h.rho_nonneg j u)⟩

/-- Replace a shown input by an independent receiver. -/
theorem klw_XB (h : Good enc p τ) (h' : Good enc p τ')
    (hac : ∀ j x s, τ' j x s = 0 → τ j x s = 0) {j : J} (hj : τ j = tX (p j)) (hj' : τ' j = tX (p j))
    {W K : X → B j → ℝ} (hW : IsChan W) (hK : IsChan K) :
    klw enc (update τ j (tB (p j) W)) (update τ' j (tB (p j) K)) ≤
      klw enc τ τ' + hanVal W K (rho enc τ p j) := by
  rw [klw_rho j, klw_rho j enc τ τ', hanVal, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  simp only [side_update, update_self, hj, hj']
  rw [sum_rl_tB, sum_rl_tX]
  exact step_le hK (ρ := rho enc τ p j u) (ρ' := rho enc τ' p j u) (h'.rho_nonneg j u)
    (rho_ac h' hac j u) ⟨_, isCoupling_out (fun i o => (hW.pos i o).le) hW.sum (h.rho_nonneg j u)⟩

theorem coupling_hop {T : Type} [Fintype T] {W : X → Y → ℝ} (hW : IsChan W) {pT : T → ℝ}
    (hT : ∀ t, 0 < pT t) (hT1 : ∑ t, pT t = 1) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    ∃ A, IsCoupling A (fun t => mass μ * pT t) (out W μ) := by
  have h3 := isCoupling_prod_right (fun y => out_nonneg (fun i o => (hW.pos i o).le) hμ y)
    (fun t => (hT t).le) hT1
  rw [mass_out hW.sum] at h3
  exact ⟨_, h3⟩

/-- The projection costs of the second hop. -/
def hopVal {T U : Type} [Fintype T] [Fintype U] (W : X → Y → ℝ) (K₂ : T → Y → ℝ) (pT : T → ℝ)
    (ρ : U → X → ℝ) : ℝ := ∑ u, otc K₂ (fun t => mass (ρ u) * pT t) (out W (ρ u))

/-- Replace the shown independent receiver by the channel output. -/
theorem klw_BY (h : Good enc p τ) (h' : Good enc p τ')
    (hac : ∀ j x s, τ' j x s = 0 → τ j x s = 0) {j : J} {pT : B j → ℝ} {K₁ : X → B j → ℝ}
    (hT : ∀ t, 0 < pT t) (hT1 : ∑ t, pT t = 1) (hK₁ : IsChan K₁)
    (hj : τ j = tB (p j) fun _ => pT) (hj' : τ' j = tB (p j) K₁)
    {W : X → Y → ℝ} (hW : IsChan W) {K₂ : B j → Y → ℝ} (hK₂ : IsChan K₂) :
    klw enc (update τ j (tY (p j) W)) (update τ' j (tY (p j) fun x y => ∑ t, K₁ x t * K₂ t y)) ≤
      klw enc τ τ' + hopVal W K₂ pT (rho enc τ p j) := by
  rw [klw_rho j, klw_rho j enc τ τ', hopVal, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  simp only [side_update, update_self, hj, hj']
  rw [sum_rl_tY, sum_rl_tB, out_const, ← out_out]
  have h0 := h.rho_nonneg j u
  have h1 := h'.rho_nonneg j u
  refine step_le hK₂ (ρ := fun t => mass (rho enc τ p j u) * pT t)
    (ρ' := out K₁ (rho enc τ' p j u)) (fun t => out_nonneg (fun i o => (hK₁.pos i o).le) h1 t)
    (fun t ht => ?_) (coupling_hop hW hT hT1 h0)
  have h2 : mass (rho enc τ p j u) = 0 := sum_eq_zero fun x _ => rho_ac h' hac j u x <|
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg (h1 x) (hK₁.pos x t).le).mp ht x (mem_univ x))).resolve_right (hK₁.pos x t).ne'
  rw [h2, zero_mul]

/-! ### Entropies -/

/-- The rate of a letter whose observation is given to the detector. -/
theorem info_sub_info (h : Good enc p τ) {j : J} (hj : τ j = tX (p j)) {W : X → Y → ℝ}
    (hW : IsChan W) :
    info (p j) (rho enc τ p j) - info (out W (p j)) (fun u => out W (rho enc τ p j u)) =
      nh enc τ - nh enc (update τ j (tY (p j) W)) - ∑ x, rl (p j x) 1 +
        ∑ y, rl (out W (p j) y) 1 := by
  rw [info_expand (h.rho_nonneg j) (h.sum_rho j), info_expand
    (fun u y => out_nonneg (fun i o => (hW.pos i o).le) (h.rho_nonneg j u) y) (fun y => by
      simp only [out]; rw [sum_comm]; simp_rw [← sum_mul, h.sum_rho]), nh_rho j enc τ,
    nh_rho j enc (update _ _ _)]
  simp only [side_update, update_self, hj, sum_rl_tX_one, sum_rl_tY_one, mass_out hW.sum]
  simp only [rho_fun]
  ring

theorem sum_rl_mul {T : Type} [Fintype T] {c : ℝ} {pT : T → ℝ} (hT : ∀ t, 0 < pT t)
    (hT1 : ∑ t, pT t = 1) : ∑ t, rl (c * pT t) 1 = rl c 1 + c * ∑ t, rl (pT t) 1 := by
  rcases eq_or_ne c 0 with h | h
  · simp [h]
  · have h1 (t : T) : rl (c * pT t) 1 = pT t * rl c 1 + c * rl (pT t) 1 := by
      simp only [rl, div_one, log_mul h (hT t).ne']; ring
    simp_rw [h1, sum_add_distrib, ← sum_mul, ← mul_sum, hT1, one_mul]

theorem nh_B (h : Good enc p τ) (j : J) {pT : B j → ℝ} (hT : ∀ t, 0 < pT t)
    (hT1 : ∑ t, pT t = 1) : nh enc (update τ j (tB (p j) fun _ => pT)) =
      ∑ u, rl (mass (rho enc τ p j u)) 1 + ∑ t, rl (pT t) 1 := by
  rw [nh_rho j]
  simp only [side_update, update_self, sum_rl_tB_one, out_const]
  change ∑ u, ∑ t, rl (mass (rho enc τ p j u) * pT t) 1 = _
  simp_rw [sum_rl_mul hT hT1, sum_add_distrib, ← sum_mul, h.sum_mass_rho, one_mul]

/-- The rate of a letter with an independent receiver. -/
theorem info_B (h : Good enc p τ) {j : J} (hj : τ j = tX (p j)) {pT : B j → ℝ}
    (hT : ∀ t, 0 < pT t) (hT1 : ∑ t, pT t = 1) :
    info (p j) (rho enc τ p j) = nh enc τ - nh enc (update τ j (tB (p j) fun _ => pT)) -
      ∑ x, rl (p j x) 1 + ∑ t, rl (pT t) 1 := by
  rw [info_expand (h.rho_nonneg j) (h.sum_rho j), nh_B h j hT hT1, nh_rho j enc τ]
  simp only [hj, sum_rl_tX_one]
  simp only [rho_fun]
  ring

/-- The conditional output entropy of a letter with an independent receiver. -/
theorem sum_nent_out (h : Good enc p τ) {j : J} {pT : B j → ℝ} (hT : ∀ t, 0 < pT t)
    (hT1 : ∑ t, pT t = 1) (hj : τ j = tB (p j) fun _ => pT) {W : X → Y → ℝ} (hW : IsChan W) :
    ∑ u, nent (out W (rho enc τ p j u)) =
      nh enc (update τ j (tY (p j) W)) - nh enc τ + ∑ t, rl (pT t) 1 := by
  have h1 := nh_B h j hT hT1
  rw [← hj, update_eq_self] at h1
  rw [h1, nh_rho j]
  simp only [side_update, update_self, sum_rl_tY_one]
  have h2 (u : Aux M X Y B j) : nent (out W (rho enc τ p j u)) =
      ∑ y, rl (out W (rho enc τ p j u) y) 1 - rl (mass (rho enc τ p j u)) 1 := by
    have h0 := h.rho_nonneg j u
    have h3 (y : Y) : rl (out W (rho enc τ p j u) y) (mass (out W (rho enc τ p j u))) =
        rl (out W (rho enc τ p j u) y) 1 -
          out W (rho enc τ p j u) y * log (mass (out W (rho enc τ p j u))) := by
      have := rl_mul_right (a := out W (rho enc τ p j u) y)
        (b := mass (out W (rho enc τ p j u))) (c := 1) fun hne => ⟨(sum_pos' (fun y _ =>
          out_nonneg (fun i o => (hW.pos i o).le) h0 y) ⟨y, mem_univ y, (out_nonneg
            (fun i o => (hW.pos i o).le) h0 y).lt_of_ne hne.symm⟩).ne', one_ne_zero⟩
      simpa using this
    simp only [nent]
    simp_rw [h3]
    rw [sum_sub_distrib, ← sum_mul]
    congr 1
    rw [← mass_out hW.sum (rho enc τ p j u), rl, div_one]; rfl
  simp_rw [h2, sum_sub_distrib]
  simp only [rho_fun]
  ring

/-! ### Coarser auxiliaries -/

variable {D : ∀ j, X ⊕ Y ⊕ B j → X ⊕ Y ⊕ B j → ℝ}

/-- `τ'` shows a degraded version of every symbol that `τ` shows, except for letter `j`. -/
structure Degraded (τ τ' : ∀ j, X → X ⊕ Y ⊕ B j → ℝ) (D : ∀ j, X ⊕ Y ⊕ B j → X ⊕ Y ⊕ B j → ℝ)
    (j : J) : Prop where
  nonneg : ∀ i r s, 0 ≤ D i r s
  sum : ∀ i r, ∑ s, D i r s = 1
  eq : ∀ i, i ≠ j → ∀ x s, τ' i x s = ∑ r, τ i x r * D i r s

variable [DecidableEq M]

/-- The channel between the auxiliaries. -/
def mixG (D : ∀ j, X ⊕ Y ⊕ B j → X ⊕ Y ⊕ B j → ℝ) (j : J) (u v : Aux M X Y B j) : ℝ :=
  if u.1 = v.1 then ∏ i : {i // i ≠ j}, D i (u.2 i) (v.2 i) else 0

theorem mixG_nonneg {j : J} (h : Degraded τ τ' D j) (u v : Aux M X Y B j) : 0 ≤ mixG D j u v := by
  unfold mixG; split_ifs
  exacts [prod_nonneg fun i _ => h.nonneg _ _ _, le_rfl]

theorem mixG_sum {j : J} (h : Degraded τ τ' D j) (u : Aux M X Y B j) : ∑ v, mixG D j u v = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mixG]
  rw [sum_eq_single u.1 (fun m _ hm => by simp [hm.symm]) (by simp)]
  simp only [ite_true]
  rw [← Fintype.prod_sum]
  simp [h.sum]

theorem rho_degraded {j : J} (h : Degraded τ τ' D j) (v : Aux M X Y B j) (x : X) :
    rho enc τ' p j v x = ∑ u, mixG D j u v * rho enc τ p j u x := by
  rw [Fintype.sum_prod_type]
  simp only [mixG, rho, ite_mul, zero_mul]
  rw [sum_eq_single v.1 (fun m _ hm => by simp [hm]) (by simp), side_degrade j h.eq, sum_mul]
  simp only [ite_true]
  exact sum_congr rfl fun w _ => by ring

theorem out_rho_degraded {j : J} (h : Degraded τ τ' D j) {O : Type} [Fintype O] (W : X → O → ℝ)
    (v : Aux M X Y B j) (o : O) :
    out W (rho enc τ' p j v) o = ∑ u, mixG D j u v * out W (rho enc τ p j u) o := by
  simp only [out, rho_degraded h, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by ring

theorem hanVal_degraded (hg : Good enc p τ) {j : J} (h : Degraded τ τ' D j) {O : Type} [Fintype O]
    {W K : X → O → ℝ} (hW : IsChan W) (hK : IsChan K) :
    hanVal W K (rho enc τ' p j) ≤ hanVal W K (rho enc τ p j) := by
  have h1 := otc_mix_le hK (mixG_nonneg h) (mixG_sum h) (μ := rho enc τ p j)
    (ν := fun u => out W (rho enc τ p j u)) fun u =>
      ⟨_, isCoupling_out (fun i o => (hW.pos i o).le) hW.sum (hg.rho_nonneg j u)⟩
  simp only [hanVal]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) h1
  congr 1
  · funext x; exact rho_degraded h v x
  · funext o; exact out_rho_degraded h W v o

theorem mass_rho_degraded {j : J} (h : Degraded τ τ' D j) (v : Aux M X Y B j) :
    mass (rho enc τ' p j v) = ∑ u, mixG D j u v * mass (rho enc τ p j u) := by
  simp only [mass, rho_degraded h, mul_sum]; exact sum_comm

theorem hopVal_degraded (hg : Good enc p τ) {j : J} (h : Degraded τ τ' D j) {T : Type} [Fintype T]
    {W : X → Y → ℝ} (hW : IsChan W) {K₂ : T → Y → ℝ} (hK : IsChan K₂) {pT : T → ℝ}
    (hT : ∀ t, 0 < pT t) (hT1 : ∑ t, pT t = 1) :
    hopVal W K₂ pT (rho enc τ' p j) ≤ hopVal W K₂ pT (rho enc τ p j) := by
  have h1 := otc_mix_le hK (mixG_nonneg h) (mixG_sum h)
    (μ := fun u t => mass (rho enc τ p j u) * pT t)
    (ν := fun u => out W (rho enc τ p j u)) fun u =>
      coupling_hop hW hT hT1 (hg.rho_nonneg j u)
  simp only [hopVal]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) h1
  congr 1
  · funext t; rw [mass_rho_degraded h, sum_mul]; exact sum_congr rfl fun u _ => by ring
  · funext o; exact out_rho_degraded h W v o

theorem hopVal_sub_degraded (hg : Good enc p τ) {j : J} (h : Degraded τ τ' D j) {T : Type}
    [Fintype T] {W : X → Y → ℝ} (hW : IsChan W) {K₂ : T → Y → ℝ} (hK : IsChan K₂) {pT : T → ℝ}
    (hT : ∀ t, 0 < pT t) (hT1 : ∑ t, pT t = 1) :
    hopVal W K₂ pT (rho enc τ' p j) - ∑ u, nent (out W (rho enc τ' p j u)) ≤
      hopVal W K₂ pT (rho enc τ p j) - ∑ u, nent (out W (rho enc τ p j u)) := by
  have h1 := otc_sub_nent_mix_le hK hT (mixG_nonneg h) (mixG_sum h)
    (ν := fun u => out W (rho enc τ p j u)) fun u => by
      rw [mass_out hW.sum]; exact coupling_hop hW hT hT1 (hg.rho_nonneg j u)
  simp only [mass_out hW.sum] at h1
  simp only [hopVal, ← sum_sub_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) h1
  have h2 : out W (rho enc τ' p j v) = fun o => ∑ u, mixG D j u v * out W (rho enc τ p j u) o :=
    funext fun o => out_rho_degraded h W v o
  rw [← h2, mass_out hW.sum]

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
