import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Convexity

/-! Theorem 2, Part 1: the Fenchel–Legendre dual `E_f(r) = sup_{λ ∈ [0,1]} (Φ_f(λ) - λ r)`
(`eq:fenchel-dual`) and the shape of `E_f`: nonincreasing, `1`-Lipschitz and convex on
`[0, ∞)`, with `E_f(0) = Φ_f(1)`.

The minimax step is a one-dimensional statement proved directly (`minimax_1d`): for a family of
points `(x_i, y_i)` that is convex up to domination, if every point has `max(x_i, y_i) > c`,
then one weight `λ ∈ [0, 1]` has `(1-λ) x_i + λ y_i ≥ c` for all `i`. It replaces the appeal to
Sion's minimax theorem. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

/-- One-dimensional minimax lemma. -/
theorem minimax_1d {ι : Type*} (x y : ι → ℝ)
    (hconv : ∀ i j (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      ∃ k, x k ≤ θ * x i + (1 - θ) * x j ∧ y k ≤ θ * y i + (1 - θ) * y j)
    (c : ℝ) (hc : ∀ k, c < max (x k) (y k)) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ ∀ i, c ≤ (1 - lam) * x i + lam * y i := by
  classical
  have hyc : ∀ i, x i < c → c < y i := fun i hi => by
    rcases lt_max_iff.mp (hc i) with h | h
    · linarith
    · exact h
  have hxc : ∀ i, y i < c → c < x i := fun i hi => by
    rcases lt_max_iff.mp (hc i) with h | h
    · exact h
    · linarith
  let ℓ : ι → ℝ := fun i => if x i < c then (c - x i) / (y i - x i) else 0
  have hℓ0 : ∀ i, 0 ≤ ℓ i := by
    intro i
    simp only [ℓ]
    split_ifs with h
    · exact div_nonneg (by linarith) (by linarith [hyc i h])
    · exact le_rfl
  have hℓ1 : ∀ i, ℓ i ≤ 1 := by
    intro i
    simp only [ℓ]
    split_ifs with h
    · rw [div_le_one (by linarith [hyc i h])]; linarith [hyc i h]
    · norm_num
  have hpair : ∀ i j, y j < c → ℓ i * (x j - y j) ≤ x j - c := by
    intro i j hj
    have hxj := hxc j hj
    simp only [ℓ]
    split_ifs with hi
    · have hyi := hyc i hi
      have ha : 0 < y i - x i := by linarith
      have hb : 0 < x j - y j := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ ha]
      by_contra hcon
      push Not at hcon
      set a := y i - x i with hadef
      set b := x j - y j with hbdef
      have hab : 0 < a + b := by linarith
      obtain ⟨k, hk1, hk2⟩ := hconv i j (b / (a + b)) (div_nonneg hb.le hab.le)
        (by rw [div_le_one hab]; linarith)
      have hθ : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
      rw [hθ] at hk1 hk2
      have e1 : b / (a + b) * x i + a / (a + b) * x j = (b * x i + a * x j) / (a + b) := by
        field_simp
      have e2 : b / (a + b) * y i + a / (a + b) * y j = (b * x i + a * x j) / (a + b) := by
        field_simp; rw [hadef, hbdef]; ring
      have hlt : (b * x i + a * x j) / (a + b) < c := by
        rw [div_lt_iff₀ hab]; nlinarith
      have := hc k
      rw [e1] at hk1; rw [e2] at hk2
      have : max (x k) (y k) < c := max_lt (by linarith) (by linarith)
      linarith
    · rw [zero_mul]; linarith
  have hbdd : BddAbove (Set.range ℓ) := ⟨1, by rintro _ ⟨i, rfl⟩; exact hℓ1 i⟩
  refine ⟨⨆ i, ℓ i, Real.iSup_nonneg hℓ0, Real.iSup_le hℓ1 zero_le_one, fun j => ?_⟩
  set lam := ⨆ i, ℓ i
  have lam0 : 0 ≤ lam := Real.iSup_nonneg hℓ0
  have lam1 : lam ≤ 1 := Real.iSup_le hℓ1 zero_le_one
  by_cases hxj : x j < c
  · have hyj := hyc j hxj
    have hl : ℓ j ≤ lam := le_ciSup hbdd j
    have : ℓ j = (c - x j) / (y j - x j) := if_pos hxj
    rw [this, div_le_iff₀ (by linarith)] at hl
    linarith
  · by_cases hyj : y j < c
    · have hxj' := hxc j hyj
      have hlam : lam ≤ (x j - c) / (x j - y j) :=
        Real.iSup_le (fun i => by rw [le_div_iff₀ (by linarith)]; exact hpair i j hyj)
          (div_nonneg (by linarith) (by linarith))
      rw [le_div_iff₀ (by linarith)] at hlam
      linarith
    · push Not at hxj hyj
      nlinarith [mul_le_mul_of_nonneg_left hxj (sub_nonneg.mpr lam1),
        mul_le_mul_of_nonneg_left hyj lam0]

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴]

/-- The empty auxiliary sequence (`m = 0`). -/
def AuxSeq.empty (μ : ProbDist (𝒳 × 𝒴)) : AuxSeq μ where
  Ω := 𝒳 × 𝒴
  P := μ
  X := Prod.fst
  Y := Prod.snd
  law := map_id_cdpd μ
  m := 0
  β := Unit
  V := fun t => t.elim0

namespace AuxSeq

variable {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ) (f : 𝒳 → 𝒴 → Bool)

lemma h_le_one (c : OutConv) : A.h f c ≤ 1 := by
  have hb : log2 (Fintype.card Bool : ℝ) = 1 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat, log2]
    exact div_self (Real.log_pos one_lt_two).ne'
  have hY : A.hY f ≤ 1 := hb ▸ condEntropy_le_log2_card _
  have hX : A.hX f ≤ 1 := hb ▸ condEntropy_le_log2_card _
  cases c
  · exact hY
  · exact max_le hY hX

lemma h_nonneg (c : OutConv) : 0 ≤ A.h f c := by
  cases c
  · exact condEntropy_nonneg _
  · exact le_trans (condEntropy_nonneg _) (le_max_left _ _)

lemma L_le_U (c : OutConv) : A.L f c ≤ A.U f c := by
  unfold L U
  exact add_le_add le_rfl (Finset.sum_le_sum fun t _ => min_le_max)

lemma empty_L (c : OutConv) : (AuxSeq.empty μ).L f c = (AuxSeq.empty μ).h f c := by
  unfold L
  rw [Finset.sum_eq_zero (fun t _ => absurd t.2 (Nat.not_lt_zero _)), add_zero]

lemma empty_U (c : OutConv) : (AuxSeq.empty μ).U f c = (AuxSeq.empty μ).h f c := by
  unfold U
  rw [Finset.sum_eq_zero (fun t _ => absurd t.2 (Nat.not_lt_zero _)), add_zero]

end AuxSeq

/-- The inner value `inf_V max{L(μ,V), U(μ,V) - r}` of `E_f(r)`. -/
def EfMu (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (μ : ProbDist (𝒳 × 𝒴)) (r : ℝ) : ℝ :=
  sInf (Set.range fun A : AuxSeq μ => max (A.L f c) (A.U f c - r))

lemma Ef_eq_sSup_EfMu (f : 𝒳 → 𝒴 → Bool) (c : OutConv) (r : ℝ) :
    Ef f c r = sSup (Set.range fun μ : ProbDist (𝒳 × 𝒴) => EfMu f c μ r) := rfl

variable (f : 𝒳 → 𝒴 → Bool) (c : OutConv)

lemma EfMu_bdd (μ : ProbDist (𝒳 × 𝒴)) (r : ℝ) :
    BddBelow (Set.range fun A : AuxSeq μ => max (A.L f c) (A.U f c - r)) :=
  ⟨0, by rintro _ ⟨A, rfl⟩; exact le_trans (A.L_nonneg f c) (le_max_left _ _)⟩

lemma EfMu_nonneg (μ : ProbDist (𝒳 × 𝒴)) (r : ℝ) : 0 ≤ EfMu f c μ r :=
  le_csInf ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ (by
    rintro _ ⟨A, rfl⟩; exact le_trans (A.L_nonneg f c) (le_max_left _ _))

lemma EfMu_le_one (μ : ProbDist (𝒳 × 𝒴)) {r : ℝ} (hr : 0 ≤ r) : EfMu f c μ r ≤ 1 := by
  refine (csInf_le (EfMu_bdd f c μ r) ⟨AuxSeq.empty μ, rfl⟩).trans ?_
  simp only [AuxSeq.empty_L, AuxSeq.empty_U]
  exact max_le ((AuxSeq.empty μ).h_le_one f c) (by linarith [(AuxSeq.empty μ).h_le_one f c])

lemma PhiMu_bdd (μ : ProbDist (𝒳 × 𝒴)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    BddBelow (Set.range fun A : AuxSeq μ => (1 - lam) * A.L f c + lam * A.U f c) :=
  ⟨0, by
    rintro _ ⟨A, rfl⟩
    have := A.L_nonneg f c; have := A.U_nonneg f c
    have : 0 ≤ 1 - lam := by linarith
    positivity⟩

lemma PhiMu_le_val (μ : ProbDist (𝒳 × 𝒴)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (A : AuxSeq μ) : PhiMu f c μ lam ≤ (1 - lam) * A.L f c + lam * A.U f c :=
  csInf_le (PhiMu_bdd f c μ h0 h1) ⟨A, rfl⟩

lemma PhiMu_nonneg (μ : ProbDist (𝒳 × 𝒴)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 ≤ PhiMu f c μ lam :=
  le_csInf ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ (by
    rintro _ ⟨A, rfl⟩
    have := A.L_nonneg f c; have := A.U_nonneg f c
    have : 0 ≤ 1 - lam := by linarith
    positivity)

lemma PhiMu_le_one (μ : ProbDist (𝒳 × 𝒴)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    PhiMu f c μ lam ≤ 1 := by
  refine (PhiMu_le_val f c μ h0 h1 (AuxSeq.empty μ)).trans ?_
  rw [AuxSeq.empty_L, AuxSeq.empty_U]
  linarith [(AuxSeq.empty μ).h_le_one f c]

/-- `Φ_{f,μ}(λ) - λ r ≤ inf_V max{L, U - r}` (the easy half of the minimax). -/
lemma PhiMu_sub_le_EfMu (μ : ProbDist (𝒳 × 𝒴)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (r : ℝ) :
    PhiMu f c μ lam - lam * r ≤ EfMu f c μ r := by
  refine le_csInf ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ ?_
  rintro _ ⟨A, rfl⟩
  have hv := PhiMu_le_val f c μ h0 h1 A
  have hL := le_max_left (A.L f c) (A.U f c - r)
  have hU := le_max_right (A.L f c) (A.U f c - r)
  nlinarith [mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr h1), mul_le_mul_of_nonneg_left hU h0]

/-- **Fenchel–Legendre dual, per `μ`.**
`inf_V max{L(μ,V), U(μ,V) - r} = sup_{λ ∈ [0,1]} (Φ_{f,μ}(λ) - λ r)`. -/
theorem fenchel_mu (μ : ProbDist (𝒳 × 𝒴)) {r : ℝ} (hr : 0 ≤ r) :
    EfMu f c μ r = sSup ((fun lam => PhiMu f c μ lam - lam * r) '' Set.Icc 0 1) := by
  have hne : ((fun lam => PhiMu f c μ lam - lam * r) '' Set.Icc 0 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hbdd : BddAbove ((fun lam => PhiMu f c μ lam - lam * r) '' Set.Icc 0 1) :=
    ⟨1, by
      rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
      have := PhiMu_le_one f c μ h0 h1
      nlinarith⟩
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set S := sSup ((fun lam => PhiMu f c μ lam - lam * r) '' Set.Icc 0 1)
    set E := EfMu f c μ r
    have hcE : (S + E) / 2 < E := by linarith
    have hall : ∀ A : AuxSeq μ, (S + E) / 2 < max (A.L f c) (A.U f c - r) := fun A =>
      lt_of_lt_of_le hcE (csInf_le (EfMu_bdd f c μ r) ⟨A, rfl⟩)
    obtain ⟨lam, h0, h1, hlam⟩ := minimax_1d (fun A : AuxSeq μ => A.L f c)
      (fun A : AuxSeq μ => A.U f c - r)
      (fun A₁ A₂ θ hθ0 hθ1 => ⟨AuxSeq.slotSplit A₁ A₂ θ hθ0 hθ1,
        AuxSeq.slotSplit_L_le A₁ A₂ θ hθ0 hθ1 f c,
        by have := AuxSeq.slotSplit_U_le A₁ A₂ θ hθ0 hθ1 f c; linarith⟩)
      ((S + E) / 2) hall
    have hphi : (S + E) / 2 + lam * r ≤ PhiMu f c μ lam :=
      le_csInf ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ (by
        rintro _ ⟨A, rfl⟩
        have := hlam A
        simp only at this ⊢
        linarith)
    have hS : PhiMu f c μ lam - lam * r ≤ S := le_csSup hbdd ⟨lam, ⟨h0, h1⟩, rfl⟩
    linarith
  · refine csSup_le hne ?_
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    exact PhiMu_sub_le_EfMu f c μ h0 h1 r

variable [Nonempty 𝒳] [Nonempty 𝒴]

lemma range_mu_nonempty {γ : Type*} (F : ProbDist (𝒳 × 𝒴) → γ) : (Set.range F).Nonempty :=
  ⟨_, ⟨ProbDist.uniform, rfl⟩⟩

lemma Phi_bdd {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    BddAbove (Set.range fun μ : ProbDist (𝒳 × 𝒴) => PhiMu f c μ lam) :=
  ⟨1, by rintro _ ⟨μ, rfl⟩; exact PhiMu_le_one f c μ h0 h1⟩

lemma PhiMu_le_Phi (μ : ProbDist (𝒳 × 𝒴)) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    PhiMu f c μ lam ≤ Phi f c lam :=
  le_csSup (Phi_bdd f c h0 h1) ⟨μ, rfl⟩

lemma Phi_le_one {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : Phi f c lam ≤ 1 :=
  csSup_le (range_mu_nonempty _) (by rintro _ ⟨μ, rfl⟩; exact PhiMu_le_one f c μ h0 h1)

lemma Phi_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : 0 ≤ Phi f c lam :=
  le_trans (PhiMu_nonneg f c ProbDist.uniform h0 h1) (PhiMu_le_Phi f c _ h0 h1)

lemma Ef_bdd {r : ℝ} (hr : 0 ≤ r) :
    BddAbove (Set.range fun μ : ProbDist (𝒳 × 𝒴) => EfMu f c μ r) :=
  ⟨1, by rintro _ ⟨μ, rfl⟩; exact EfMu_le_one f c μ hr⟩

lemma EfMu_le_Ef (μ : ProbDist (𝒳 × 𝒴)) {r : ℝ} (hr : 0 ≤ r) : EfMu f c μ r ≤ Ef f c r :=
  le_csSup (Ef_bdd f c hr) ⟨μ, rfl⟩

lemma Ef_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Ef f c r :=
  le_trans (EfMu_nonneg f c ProbDist.uniform r) (EfMu_le_Ef f c _ hr)

lemma Ef_le_one {r : ℝ} (hr : 0 ≤ r) : Ef f c r ≤ 1 :=
  csSup_le (range_mu_nonempty _) (by rintro _ ⟨μ, rfl⟩; exact EfMu_le_one f c μ hr)

lemma dual_bdd (r : ℝ) (hr : 0 ≤ r) :
    BddAbove ((fun lam => Phi f c lam - lam * r) '' Set.Icc 0 1) :=
  ⟨1, by
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    have := Phi_le_one f c h0 h1
    nlinarith⟩

/-- `Φ_f(λ) - λ r ≤ E_f(r)` for `λ ∈ [0, 1]`. -/
lemma Phi_sub_le_Ef {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    Phi f c lam - lam * r ≤ Ef f c r := by
  have : Phi f c lam ≤ Ef f c r + lam * r :=
    csSup_le (range_mu_nonempty _) (by
      rintro _ ⟨μ, rfl⟩
      have := PhiMu_sub_le_EfMu f c μ h0 h1 r
      have := EfMu_le_Ef f c μ hr
      linarith)
  linarith

/-- **Theorem 2, Part 1 (`eq:fenchel-dual`).** For every `r ≥ 0`,
`E_f(r) = sup_{λ ∈ [0,1]} (Φ_f(λ) - λ r)`. -/
theorem fenchel_dual {r : ℝ} (hr : 0 ≤ r) :
    Ef f c r = sSup ((fun lam => Phi f c lam - lam * r) '' Set.Icc 0 1) := by
  have hne : ((fun lam => Phi f c lam - lam * r) '' Set.Icc 0 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  apply le_antisymm
  · refine csSup_le (range_mu_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩
    show EfMu f c μ r ≤ _
    rw [fenchel_mu f c μ hr]
    refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    have := PhiMu_le_Phi f c μ h0 h1
    exact le_trans (by linarith) (le_csSup (dual_bdd f c r hr) ⟨lam, ⟨h0, h1⟩, rfl⟩)
  · refine csSup_le hne ?_
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    exact Phi_sub_le_Ef f c h0 h1 hr

/-- The dual characterisation as a pair of inequalities: `Φ_f(λ) - λ r ≤ E_f(r)` for every
`λ ∈ [0,1]`, and every `e < E_f(r)` is beaten by some `λ ∈ [0, 1]`. -/
theorem fenchel_dual_exists {r : ℝ} (hr : 0 ≤ r) {e : ℝ} (he : e < Ef f c r) :
    ∃ lam, 0 ≤ lam ∧ lam ≤ 1 ∧ e < Phi f c lam - lam * r := by
  rw [fenchel_dual f c hr] at he
  have hne : ((fun lam => Phi f c lam - lam * r) '' Set.Icc 0 1).Nonempty :=
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  obtain ⟨_, ⟨lam, ⟨h0, h1⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne he
  exact ⟨lam, h0, h1, hlt⟩

/-- `Φ_f` is nondecreasing on `[0, 1]`. -/
theorem Phi_mono {lam lam' : ℝ} (h0 : 0 ≤ lam) (hl : lam ≤ lam') (h1 : lam' ≤ 1) :
    Phi f c lam ≤ Phi f c lam' := by
  refine csSup_le (range_mu_nonempty _) ?_
  rintro _ ⟨μ, rfl⟩
  refine le_trans ?_ (PhiMu_le_Phi f c μ (h0.trans hl) h1)
  refine le_csInf ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ ?_
  rintro _ ⟨A, rfl⟩
  have hv := PhiMu_le_val f c μ h0 (hl.trans h1) A
  have := A.L_le_U f c
  simp only
  nlinarith

/-- `E_f` is nonincreasing on `[0, ∞)`. -/
theorem Ef_antitone {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') : Ef f c r' ≤ Ef f c r := by
  rw [fenchel_dual f c (hr.trans hrr)]
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
  have := Phi_sub_le_Ef f c h0 h1 hr
  nlinarith

/-- `E_f` is `1`-Lipschitz on `[0, ∞)`. -/
theorem Ef_lipschitz {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') : Ef f c r ≤ Ef f c r' + (r' - r) := by
  rw [fenchel_dual f c hr]
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
  have := Phi_sub_le_Ef f c h0 h1 (hr.trans hrr)
  nlinarith

/-- `E_f` is convex on `[0, ∞)`. -/
theorem Ef_convex : ConvexOn ℝ (Set.Ici 0) (Ef f c) := by
  refine ⟨convex_Ici 0, fun r hr r' hr' a b ha hb hab => ?_⟩
  have hr0 : (0 : ℝ) ≤ r := hr
  have hr0' : (0 : ℝ) ≤ r' := hr'
  simp only [smul_eq_mul]
  rw [fenchel_dual f c (by positivity)]
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
  have e1 := Phi_sub_le_Ef f c h0 h1 hr0
  have e2 := Phi_sub_le_Ef f c h0 h1 hr0'
  have : Phi f c lam - lam * (a * r + b * r') =
      a * (Phi f c lam - lam * r) + b * (Phi f c lam - lam * r') := by
    have : Phi f c lam = (a + b) * Phi f c lam := by rw [hab, one_mul]
    linear_combination this
  show Phi f c lam - lam * (a * r + b * r') ≤ _
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left e1 ha, mul_le_mul_of_nonneg_left e2 hb]

/-- `E_f(0) = Φ_f(1)`. -/
theorem Ef_zero_eq_Phi_one : Ef f c 0 = Phi f c 1 := by
  rw [fenchel_dual f c le_rfl]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    simp only [mul_zero, sub_zero]
    exact Phi_mono f c h0 h1 le_rfl
  · refine le_trans (le_of_eq (by simp)) (le_csSup (dual_bdd f c 0 le_rfl)
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
