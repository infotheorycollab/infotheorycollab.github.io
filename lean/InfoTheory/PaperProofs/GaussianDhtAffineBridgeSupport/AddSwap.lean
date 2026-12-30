import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddTele

/-! # The partial swap and the block converse -/

open Real Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {J : Type} [Fintype J] [DecidableEq J] {X Y M : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype M] {B : J → Type} [∀ j, Fintype (B j)]

/-- The law of one shown symbol. -/
def marg {V : J → Type} (τ : ∀ j, X → V j → ℝ) (j : J) (s : V j) : ℝ := ∑ x, τ j x s

section General

variable {enc : (J → X) → M → ℝ} {p : J → X → ℝ} {τ : ∀ j, X → X ⊕ Y ⊕ B j → ℝ}

theorem Good.lw_nonneg (h : Good enc p τ) (m : M) (v : ∀ j, X ⊕ Y ⊕ B j) : 0 ≤ lw enc τ m v :=
  GaussianDhtAffineBridge.lw_nonneg h.enc_nonneg h.nonneg m v

theorem Good.sum_lw (h : Good enc p τ) (v : ∀ j, X ⊕ Y ⊕ B j) :
    ∑ m, lw enc τ m v = ∏ j, marg τ j (v j) := by
  simp only [lw, marg]
  rw [sum_comm, Fintype.prod_sum]
  exact sum_congr rfl fun x _ => by rw [← sum_mul, h.enc_sum, one_mul]

theorem Good.sum_marg (h : Good enc p τ) (j : J) : ∑ s, marg τ j s = 1 := by
  simp only [marg]
  rw [sum_comm]
  simp_rw [h.sum, h.p_sum]

theorem Good.sum_lw_all (h : Good enc p τ) : ∑ m, ∑ v, lw enc τ m v = 1 := by
  rw [sum_comm]
  simp_rw [h.sum_lw]
  rw [← Fintype.prod_sum]
  simp [h.sum_marg]

theorem Good.sum_lw_fun (h : Good enc p τ) (f : ∀ j, X ⊕ Y ⊕ B j → ℝ) :
    ∑ m, ∑ v, lw enc τ m v * ∑ j, f j (v j) = ∑ j, ∑ s, marg τ j s * f j s := by
  simp_rw [mul_sum]
  have h1 (m : M) : ∑ v, ∑ j, lw enc τ m v * f j (v j) = ∑ j, ∑ v, lw enc τ m v * f j (v j) :=
    sum_comm
  simp_rw [h1]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_lw_letter h.enc_sum h.sum h.p_sum j (f j)

theorem Good.lw_le (h : Good enc p τ) (m : M) (v : ∀ j, X ⊕ Y ⊕ B j) :
    lw enc τ m v ≤ ∏ j, marg τ j (v j) := by
  rw [← h.sum_lw]
  exact single_le_sum (f := fun m => lw enc τ m v) (fun m _ => h.lw_nonneg m v) (mem_univ m)

/-- The entropy of all shown symbols is at least that of the symbols without the message. -/
theorem Good.nh_le (h : Good enc p τ) : nh enc τ ≤ ∑ j, ∑ s, rl (marg τ j s) 1 := by
  have h1 : ∑ m, ∑ v, lw enc τ m v * ∑ j, log (marg τ j (v j)) = ∑ j, ∑ s, rl (marg τ j s) 1 := by
    rw [h.sum_lw_fun fun j s => log (marg τ j s)]
    simp [rl]
  rw [← h1]
  refine sum_le_sum fun m _ => sum_le_sum fun v _ => ?_
  rcases (h.lw_nonneg m v).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have h2 := h.lw_le m v
    have h3 := h0.trans_le h2
    rw [rl, div_one, ← log_prod fun j _ => (prod_ne_zero_iff.mp h3.ne') j (mem_univ j)]
    exact mul_le_mul_of_nonneg_left (log_le_log h0 h2) h0.le

/-- Subadditivity of entropy, with the message counted by its size. -/
theorem Good.neg_nh_le (h : Good enc p τ) :
    -nh enc τ ≤ log (Fintype.card M) - ∑ j, ∑ s, rl (marg τ j s) 1 := by
  have hM : 0 < (Fintype.card M : ℝ) := by
    rcases isEmpty_or_nonempty M with hM | hM
    · have := h.sum_lw_all; simp at this
    · exact_mod_cast Fintype.card_pos
  have hm0 (j : J) (s : X ⊕ Y ⊕ B j) : 0 ≤ marg τ j s := sum_nonneg fun x _ => h.nonneg j x s
  let Q (v : ∀ j, X ⊕ Y ⊕ B j) : ℝ := (Fintype.card M : ℝ)⁻¹ * ∏ j, marg τ j (v j)
  have hQ : ∑ _m : M, ∑ v, Q v = 1 := by
    simp only [Q, ← mul_sum]
    rw [← Fintype.prod_sum]
    simp [h.sum_marg, hM.ne']
  have h1 := rl_sum_le (univ : Finset (M × ∀ j, X ⊕ Y ⊕ B j)) (fun q => lw enc τ q.1 q.2)
    (fun q => Q q.2) (fun q _ => h.lw_nonneg _ _)
    (fun q _ => mul_nonneg (inv_pos.mpr hM).le (prod_nonneg fun j _ => hm0 _ _)) fun q _ hq => by
      have h2 := h.lw_le q.1 q.2
      rw [(mul_eq_zero.mp hq).resolve_left (inv_pos.mpr hM).ne'] at h2
      exact le_antisymm h2 (h.lw_nonneg _ _)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only at h1
  rw [h.sum_lw_all, hQ, rl_self] at h1
  have h3 (m : M) (v : ∀ j, X ⊕ Y ⊕ B j) : rl (lw enc τ m v) (Q v) =
      rl (lw enc τ m v) 1 + lw enc τ m v * log (Fintype.card M) -
        lw enc τ m v * ∑ j, log (marg τ j (v j)) := by
    rcases (h.lw_nonneg m v).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h4 := (h0.trans_le (h.lw_le m v)).ne'
      rw [rl_mul_right fun _ => ⟨(inv_pos.mpr hM).ne', h4⟩, log_inv,
        log_prod fun j _ => (prod_ne_zero_iff.mp h4) j (mem_univ j)]
      ring
  simp_rw [h3, sum_sub_distrib, sum_add_distrib, ← sum_mul] at h1
  rw [h.sum_lw_all, h.sum_lw_fun fun j s => log (marg τ j s)] at h1
  have h5 : ∑ j, ∑ s, marg τ j s * log (marg τ j s) = ∑ j, ∑ s, rl (marg τ j s) 1 := by simp [rl]
  rw [h5] at h1
  simp only [nh]
  linarith

end General

namespace Sys

variable (𝒮 : Sys J X Y B)

/-- From the coarse shown symbols back to the fine ones. -/
def dR (j : J) : X ⊕ Y ⊕ B j → X ⊕ Y ⊕ B j → ℝ :=
  if j ∈ 𝒮.Ws then dB fun z y => out (𝒮.W j) (𝒮.p j) y * 𝒮.S j y z /
    degLaw (𝒮.p j) (𝒮.W j) (𝒮.S j) z else dI

/-- The logarithm of the law of a shown observation, for a letter in `Ws`. -/
def lY (j : J) : X ⊕ Y ⊕ B j → ℝ
  | .inr (.inl y) => if j ∈ 𝒮.Ws then log (out (𝒮.W j) (𝒮.p j) y) else 0
  | _ => 0

/-- The logarithm of the law of a shown degraded observation, for a letter in `Ws`. -/
def lZ (j : J) : X ⊕ Y ⊕ B j → ℝ
  | .inr (.inr z) => if j ∈ 𝒮.Ws then log (degLaw (𝒮.p j) (𝒮.W j) (𝒮.S j) z) else 0
  | _ => 0

variable {𝒮} {enc : (J → X) → M → ℝ} {C : Finset J}

theorem outW_pos (j : J) (y : Y) : 0 < out (𝒮.W j) (𝒮.p j) y := by
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := 𝒮.p_sum j; simp at this
  exact sum_pos (fun x _ => mul_pos (𝒮.p_pos j x) ((𝒮.hW j).pos x y)) univ_nonempty

theorem dR_nonneg (j : J) (r s : X ⊕ Y ⊕ B j) : 0 ≤ 𝒮.dR j r s := by
  unfold dR; split_ifs with h
  · have h1 (b : B j) (y : Y) : 0 ≤ out (𝒮.W j) (𝒮.p j) y * 𝒮.S j y b /
        degLaw (𝒮.p j) (𝒮.W j) (𝒮.S j) b :=
      div_nonneg (mul_nonneg (outW_pos j y).le ((𝒮.hw j h).nonneg y b)) ((𝒮.hw j h).pos b).le
    rcases r with x | y | b <;> rcases s with x' | y' | b' <;> simp only [dB]
    all_goals first | exact h1 _ _ | (split_ifs <;> norm_num) | norm_num
  · exact dI_nonneg r s

theorem st_back (i : J) (x : X) (s : X ⊕ Y ⊕ B i) :
    𝒮.st false true univ C i x s = ∑ r, 𝒮.st true true univ C i x r * 𝒮.dR i r s := by
  by_cases h : i ∈ 𝒮.Ws
  · rw [st_W rfl h, st_Y (by simp) (mem_univ i), dR, if_pos h, ← tB_dB]
    have : 𝒮.K i = fun x y => ∑ b, 𝒮.WS i x b * (out (𝒮.W i) (𝒮.p i) y * 𝒮.S i y b /
        degLaw (𝒮.p i) (𝒮.W i) (𝒮.S i) b) := funext fun x => funext fun y => (𝒮.hw i h).eq x y
    simp only [↓reduceIte]
    rw [← this]
  · rw [dR, if_neg h, ← sum_dI]
    simp [st, h]

/-- The two channels between fine and coarse symbols differ by a product of marginal laws. -/
theorem dC_dR (j : J) (r s : X ⊕ Y ⊕ B j) (hr : j ∈ 𝒮.Ws → ∃ y, r = .inr (.inl y))
    (h : 𝒮.dC j r s ≠ 0) :
    0 < 𝒮.dC j r s ∧ 0 < 𝒮.dR j s r ∧
      log (𝒮.dC j r s) - log (𝒮.dR j s r) = 𝒮.lZ j s - 𝒮.lY j r := by
  have h0 : 0 < 𝒮.dC j r s := (dC_nonneg j r s).lt_of_ne h.symm
  refine ⟨h0, ?_⟩
  by_cases hj : j ∈ 𝒮.Ws
  · rw [dC, if_pos hj] at h h0 ⊢
    rw [dR, if_pos hj]
    have hp := outW_pos (𝒮 := 𝒮) j
    have hz := (𝒮.hw j hj).pos
    obtain ⟨y, rfl⟩ := hr hj
    rcases s with x' | y' | b' <;> simp only [dY, dB, lZ, lY, hj, if_true] at h h0 ⊢
    · exact absurd rfl h
    · exact absurd rfl h
    · have h1 := hp y
      have h2 := hz b'
      refine ⟨by positivity, ?_⟩
      rw [log_div (by positivity) h2.ne', log_mul h1.ne' h0.ne']; ring
  · rw [dC, if_neg hj] at h h0 ⊢
    rw [dR, if_neg hj]
    have hrs : r = s := by by_contra hne; simp [dI, hne] at h
    subst hrs
    rcases r with x | y | b <;> simp [dI, lZ, lY, hj]

theorem sum_tB_WS (j : J) (z : B j) :
    ∑ x, 𝒮.p j x * 𝒮.WS j x z = degLaw (𝒮.p j) (𝒮.W j) (𝒮.S j) z := by
  simp only [WS, degLaw, out, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

theorem shown_Y {q : Bool} (m : M) (v : ∀ j, X ⊕ Y ⊕ B j)
    (h : lw enc (𝒮.st false q univ C) m v ≠ 0) (j : J) : ∃ y, v j = .inr (.inl y) := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) j (mem_univ j)
  rw [st_Y (by simp) (mem_univ j)] at h1
  rcases hv : v j with x' | y | b
  · rw [hv] at h1; simp [tY] at h1
  · exact ⟨y, rfl⟩
  · rw [hv] at h1; simp [tY] at h1

/-- **The partial swap.** The divergence of the full observation is at most the divergence after
the letters in `Ws` are degraded and given their null law, plus the information that the degrading
removes. -/
theorem swap (he : IsEnc enc) (hC : C ⊆ 𝒮.Os) :
    𝒮.Dv enc false univ C ≤ 𝒮.Dv enc true univ C + 𝒮.Nv enc false univ C -
      𝒮.Nv enc true univ C + ∑ j ∈ 𝒮.Ws, (𝒮.RZ j - 𝒮.RY j) := by
  let P := lw enc (𝒮.st false false univ C)
  let Q := lw enc (𝒮.st false true univ C)
  let P' := lw enc (𝒮.st true false univ C)
  let Q' := lw enc (𝒮.st true true univ C)
  let D (v z : ∀ j, X ⊕ Y ⊕ B j) : ℝ := ∏ j, 𝒮.dC j (v j) (z j)
  let R (z v : ∀ j, X ⊕ Y ⊕ B j) : ℝ := ∏ j, 𝒮.dR j (z j) (v j)
  have gP := good (𝒮 := 𝒮) (c := false) (q := false) (A := univ) he hC
  have gQ := good (𝒮 := 𝒮) (c := false) (q := true) (A := univ) he hC
  have gP' := good (𝒮 := 𝒮) (c := true) (q := false) (A := univ) he hC
  have gQ' := good (𝒮 := 𝒮) (c := true) (q := true) (A := univ) he hC
  have hD0 (v z) : 0 ≤ D v z := prod_nonneg fun j _ => dC_nonneg _ _ _
  have hR0 (z v) : 0 ≤ R z v := prod_nonneg fun j _ => dR_nonneg _ _ _
  have hD1 (v) : ∑ z, D v z = 1 := by
    simp only [D]; rw [← Fintype.prod_sum]; exact prod_eq_one fun j _ => dC_sum j (v j)
  have hP' (m z) : P' m z = ∑ v, P m v * D v z :=
    lw_degrade (fun i x s => st_coarse (subset_univ _) i x s) m z
  have hQ (m v) : Q m v = ∑ z, Q' m z * R z v := lw_degrade (fun i x s => st_back i x s) m v
  have hDR (m v z) (hv : P m v ≠ 0) (h : D v z ≠ 0) : 0 < D v z ∧ 0 < R z v ∧
      log (D v z) - log (R z v) = ∑ j, 𝒮.lZ j (z j) - ∑ j, 𝒮.lY j (v j) := by
    have h1 (j : J) := dC_dR (𝒮 := 𝒮) j (v j) (z j)
      (fun _ => shown_Y m v hv j) (prod_ne_zero_iff.mp h j (mem_univ j))
    refine ⟨prod_pos fun j _ => (h1 j).1, prod_pos fun j _ => (h1 j).2.1, ?_⟩
    simp only [D, R]
    rw [log_prod fun j _ => (h1 j).1.ne', log_prod fun j _ => (h1 j).2.1.ne', ← sum_sub_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => (h1 j).2.2
  have hpos (m v z) (h : P m v * D v z ≠ 0) : 0 < P m v ∧ 0 < Q' m z := by
    have hp : 0 < P m v := (gP.lw_nonneg m v).lt_of_ne (left_ne_zero_of_mul h).symm
    refine ⟨hp, (gQ'.lw_nonneg m z).lt_of_ne fun h0 => ?_⟩
    have h1 : P' m z = 0 := lw_ac he.nonneg gQ'.nonneg (st_ac hC) m z h0.symm
    rw [hP'] at h1
    exact h ((sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (gP.lw_nonneg m v) (hD0 v z)).mp h1 v
      (mem_univ v))
  have key (m v) : rl (P m v) (Q m v) ≤ ∑ z, (P m v * D v z * log (P m v) -
      P m v * D v z * log (Q' m z) + P m v * D v z * ∑ j, 𝒮.lZ j (z j) -
      P m v * D v z * ∑ j, 𝒮.lY j (v j)) := by
    have h1 := rl_sum_le univ (fun z => P m v * D v z) (fun z => Q' m z * R z v)
      (fun z _ => mul_nonneg (gP.lw_nonneg m v) (hD0 v z))
      (fun z _ => mul_nonneg (gQ'.lw_nonneg m z) (hR0 z v)) fun z _ hz => by
        by_contra hne
        exact (mul_pos (hpos m v z hne).2 (hDR m v z (left_ne_zero_of_mul hne)
          (right_ne_zero_of_mul hne)).2.1).ne' hz
    rw [← mul_sum, hD1, mul_one, ← hQ] at h1
    refine h1.trans (sum_le_sum fun z _ => le_of_eq ?_)
    rcases eq_or_ne (P m v * D v z) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨h2, h3⟩ := hpos m v z h0
      obtain ⟨h4, h5, h6⟩ := hDR m v z h2.ne' (right_ne_zero_of_mul h0)
      rw [rl, log_div (mul_pos h2 h4).ne' (mul_pos h3 h5).ne', log_mul h2.ne' h4.ne',
        log_mul h3.ne' h5.ne']
      have : log (D v z) = log (R z v) + (∑ j, 𝒮.lZ j (z j) - ∑ j, 𝒮.lY j (v j)) := by linarith
      rw [this]; ring
  have hsum := sum_le_sum fun m (_ : m ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => key m v
  have e1 : ∑ m, ∑ v, ∑ z, P m v * D v z * log (P m v) = 𝒮.Nv enc false univ C := by
    refine sum_congr rfl fun m _ => sum_congr rfl fun v _ => ?_
    simp_rw [← sum_mul, ← mul_sum, hD1, mul_one]
    simp [rl, P]
  have e2 : ∑ m, ∑ v, ∑ z, P m v * D v z * log (Q' m z) =
      𝒮.Nv enc true univ C - 𝒮.Dv enc true univ C := by
    have h1 (m : M) : ∑ v, ∑ z, P m v * D v z * log (Q' m z) = ∑ z, P' m z * log (Q' m z) := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by rw [← sum_mul, ← hP']
    simp_rw [h1]
    simp only [Nv, Dv, nh, klw, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => sum_congr rfl fun z _ => ?_
    change P' m z * log (Q' m z) = rl (P' m z) 1 - rl (P' m z) (Q' m z)
    rcases (gP'.lw_nonneg m z).eq_or_lt with h0 | h0
    · have : P' m z = 0 := h0.symm
      simp [this]
    · have h0 : 0 < P' m z := h0
      have h2 : Q' m z ≠ 0 := fun h => h0.ne' (lw_ac he.nonneg gQ'.nonneg (st_ac hC) m z h)
      rw [rl, rl, div_one, log_div h0.ne' h2]; ring
  have e3 : ∑ m, ∑ v, ∑ z, P m v * D v z * ∑ j, 𝒮.lZ j (z j) = ∑ j ∈ 𝒮.Ws, 𝒮.RZ j := by
    have h1 (m : M) : ∑ v, ∑ z, P m v * D v z * ∑ j, 𝒮.lZ j (z j) =
        ∑ z, P' m z * ∑ j, 𝒮.lZ j (z j) := by
      rw [sum_comm]
      exact sum_congr rfl fun z _ => by rw [← sum_mul, ← hP']
    simp_rw [h1]
    rw [gP'.sum_lw_fun, ← sum_subset (subset_univ 𝒮.Ws) fun j _ hj => ?_]
    · refine sum_congr rfl fun j hj => ?_
      simp only [marg, st_W rfl hj, Fintype.sum_sum_type, tB, lZ, hj, if_true, sum_const_zero,
        zero_mul, zero_add, RZ, rl, div_one]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_tB_WS]
    · refine sum_eq_zero fun s _ => ?_
      rcases s with x | y | b <;> simp [lZ, hj]
  have e4 : ∑ m, ∑ v, ∑ z, P m v * D v z * ∑ j, 𝒮.lY j (v j) = ∑ j ∈ 𝒮.Ws, 𝒮.RY j := by
    have h1 (m : M) (v) : ∑ z, P m v * D v z * ∑ j, 𝒮.lY j (v j) = P m v * ∑ j, 𝒮.lY j (v j) := by
      rw [← sum_mul, ← mul_sum, hD1, mul_one]
    simp_rw [h1]
    rw [gP.sum_lw_fun, ← sum_subset (subset_univ 𝒮.Ws) fun j _ hj => ?_]
    · refine sum_congr rfl fun j hj => ?_
      simp only [marg, st_Y (c := false) (by simp) (mem_univ j), Fintype.sum_sum_type, tY, lY, hj,
        if_true, sum_const_zero, zero_mul, zero_add, add_zero, RY, rl, div_one]
      rfl
    · refine sum_eq_zero fun s _ => ?_
      rcases s with x | y | b <;> simp [lY, hj]
  simp_rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib] at hsum
  rw [e1, e2, e3, e4] at hsum
  rw [sum_sub_distrib]
  have h7 : ∑ m, ∑ v, rl (P m v) (Q m v) = 𝒮.Dv enc false univ C := rfl
  linarith

end Sys

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
