import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Ent

/-! # Further entropy tools: binary formula, products, transport, size bound, divergence. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

theorem binEntropy_eq' (t : ℝ) :
    Real.binEntropy t = -t * Real.log t - (1 - t) * Real.log (1 - t) := by
  simp [Real.binEntropy, Real.log_inv]; ring

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}

/-- `cent` written as `-∑ μ log P(F | G)`. -/
theorem cent_eq_sum (hμ : ∀ ω, 0 ≤ μ ω) {α β : Type*} (F : Ω → α) (G : Ω → β) :
    cent μ F G = -∑ ω, μ ω * Real.log (mass μ (fun ω => (F ω, G ω)) ω / mass μ G ω) := by
  unfold cent ent
  have : ∀ ω, μ ω * Real.log (mass μ (fun ω => (F ω, G ω)) ω / mass μ G ω) =
      μ ω * Real.log (mass μ (fun ω => (F ω, G ω)) ω) - μ ω * Real.log (mass μ G ω) := by
    intro ω
    rcases (hμ ω).lt_or_eq with hp | hz
    · rw [Real.log_div (hp.trans_le (self_le_mass hμ _ ω)).ne'
        (hp.trans_le (self_le_mass hμ _ ω)).ne']; ring
    · simp [← hz]
  simp_rw [this, sum_sub_distrib]; ring

/-- Posterior probability of `F = true` given the class of `G`. -/
def post (μ : Ω → ℝ) {β : Type*} (F : Ω → Bool) (G : Ω → β) (ω : Ω) : ℝ :=
  (∑ ω', if F ω' = true ∧ G ω' = G ω then μ ω' else 0) / mass μ G ω

theorem post_eq_of {β : Type*} (F : Ω → Bool) (G : Ω → β) {ω ω' : Ω} (h : G ω = G ω') :
    post μ F G ω = post μ F G ω' := by
  unfold post; rw [mass_eq_of G h, h]

/-- The conditional entropy of a binary variable is the average binary entropy of its posterior. -/
theorem cent_bool (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*} (F : Ω → Bool) (G : Ω → β) :
    cent μ F G = ∑ ω, μ ω * Real.binEntropy (post μ F G ω) := by
  rw [cent_eq_sum hμ, ← sum_neg_distrib]
  simp_rw [← mul_neg]
  rw [sum_tower hμ G]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  set mG := mass μ G ω
  set m1 := ∑ ω', if F ω' = true ∧ G ω' = G ω then μ ω' else 0
  set m0 := ∑ ω', if F ω' = false ∧ G ω' = G ω then μ ω' else 0
  have hsplit : mG = m1 + m0 := by
    simp only [mG, m1, m0, mass, ← sum_add_distrib]
    refine sum_congr rfl fun ω' _ => ?_
    cases F ω' <;> by_cases h : G ω' = G ω <;> simp [h]
  -- masses of the pair classes
  have hpair : ∀ ω', G ω' = G ω →
      mass μ (fun ω => (F ω, G ω)) ω' = if F ω' = true then m1 else m0 := by
    intro ω' hω'
    simp only [mass, Prod.mk.injEq, m1, m0]
    cases hF : F ω' <;> simp only [hω'] <;> rfl
  have hnum : (∑ ω', if G ω' = G ω then μ ω' * -Real.log
      (mass μ (fun ω => (F ω, G ω)) ω' / mass μ G ω') else 0) =
      m1 * -Real.log (m1 / mG) + m0 * -Real.log (m0 / mG) := by
    simp only [m1, m0, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun ω' _ => ?_
    by_cases h : G ω' = G ω
    · rw [if_pos h, hpair ω' h, mass_eq_of G h]
      cases F ω' <;> simp [h] <;> exact Or.inl rfl
    · simp [h]
  rw [hnum]
  rcases (mass_nonneg hμ G ω).lt_or_eq with hp | hz
  · unfold post
    change _ / mG = Real.binEntropy (m1 / mG)
    have h0 : m0 / mG = 1 - m1 / mG := by
      rw [eq_sub_iff_add_eq, ← add_div, add_comm m0 m1, ← hsplit, div_self hp.ne']
    rw [binEntropy_eq', ← h0]
    ring
  · have hm1 : m1 = 0 ∧ m0 = 0 := by
      have a1 : 0 ≤ m1 := sum_nonneg fun ω' _ => by split_ifs <;> simp [hμ]
      have a0 : 0 ≤ m0 := sum_nonneg fun ω' _ => by split_ifs <;> simp [hμ]
      constructor <;> linarith
    unfold post
    simp [hm1.1, hm1.2, ← hz, m1]

/-- Transport of entropy along an equivalence. -/
theorem ent_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) {α : Type*} (F : Ω → α) :
    ent (μ ∘ e) (F ∘ e) = ent μ F := by
  unfold ent mass
  congr 1
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun ω' _ => ?_
  congr 2
  rw [← Equiv.sum_comp e]
  rfl

theorem cent_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) {α β : Type*} (F : Ω → α)
    (G : Ω → β) : cent (μ ∘ e) (F ∘ e) (G ∘ e) = cent μ F G := by
  unfold cent
  rw [← ent_equiv e G, ← ent_equiv e (fun ω => (F ω, G ω))]
  rfl

section Product

variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {μ₁ : Ω₁ → ℝ} {μ₂ : Ω₂ → ℝ}

theorem mass_prod {α β : Type*} (F₁ : Ω₁ → α) (F₂ : Ω₂ → β) (ω : Ω₁ × Ω₂) :
    mass (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) (fun ω => (F₁ ω.1, F₂ ω.2)) ω =
      mass μ₁ F₁ ω.1 * mass μ₂ F₂ ω.2 := by
  unfold mass
  rw [Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Prod.mk.injEq]
  by_cases h1 : F₁ a = F₁ ω.1 <;> by_cases h2 : F₂ b = F₂ ω.2 <;> simp [h1, h2]

/-- Entropy of independent variables adds. -/
theorem ent_prod (h₁ : ∀ a, 0 ≤ μ₁ a) (h₂ : ∀ b, 0 ≤ μ₂ b) {α β : Type*}
    (F₁ : Ω₁ → α) (F₂ : Ω₂ → β) :
    ent (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) (fun ω => (F₁ ω.1, F₂ ω.2)) =
      (∑ b, μ₂ b) * ent μ₁ F₁ + (∑ a, μ₁ a) * ent μ₂ F₂ := by
  unfold ent
  simp_rw [mass_prod F₁ F₂]
  rw [Fintype.sum_prod_type]
  have : ∀ a b, μ₁ a * μ₂ b * Real.log (mass μ₁ F₁ a * mass μ₂ F₂ b) =
      μ₂ b * (μ₁ a * Real.log (mass μ₁ F₁ a)) + μ₁ a * (μ₂ b * Real.log (mass μ₂ F₂ b)) := by
    intro a b
    rcases (h₁ a).lt_or_eq with p1 | z1
    · rcases (h₂ b).lt_or_eq with p2 | z2
      · rw [Real.log_mul (p1.trans_le (self_le_mass h₁ F₁ a)).ne'
          (p2.trans_le (self_le_mass h₂ F₂ b)).ne']; ring
      · simp [← z2]
    · simp [← z1]
  simp_rw [this, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [← mul_sum]
  ring

/-- Conditional entropy of independent pairs adds. -/
theorem cent_prod (h₁ : ∀ a, 0 ≤ μ₁ a) (h₂ : ∀ b, 0 ≤ μ₂ b) {α α' β β' : Type*}
    (F₁ : Ω₁ → α) (G₁ : Ω₁ → α') (F₂ : Ω₂ → β) (G₂ : Ω₂ → β') :
    cent (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) (fun ω => (F₁ ω.1, F₂ ω.2))
        (fun ω => (G₁ ω.1, G₂ ω.2)) =
      (∑ b, μ₂ b) * cent μ₁ F₁ G₁ + (∑ a, μ₁ a) * cent μ₂ F₂ G₂ := by
  unfold cent
  beta_reduce
  have : ent (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2)
      (fun ω => ((F₁ ω.1, F₂ ω.2), (G₁ ω.1, G₂ ω.2))) =
      ent (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2)
      (fun ω => ((F₁ ω.1, G₁ ω.1), (F₂ ω.2, G₂ ω.2))) :=
    ent_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  rw [this, ent_prod h₁ h₂ (fun a => (F₁ a, G₁ a)) (fun b => (F₂ b, G₂ b)),
    ent_prod h₁ h₂ G₁ G₂]
  ring

end Product

/-- Entropy is at most the logarithm of the number of values (probability weights). -/
theorem ent_le_log_card (hμ : ∀ ω, 0 ≤ μ ω) (h1 : ∑ ω, μ ω = 1) {α : Type*} (F : Ω → α)
    (T : Finset α) (hT : ∀ ω, F ω ∈ T) : ent μ F ≤ Real.log T.card := by
  have hTpos : 0 < (T.card : ℝ) := by
    obtain ⟨ω⟩ : Nonempty Ω := by
      by_contra h; rw [not_nonempty_iff] at h; simp at h1
    exact Nat.cast_pos.2 (card_pos.2 ⟨_, hT ω⟩)
  -- ∑ μ/m ≤ |T|
  have hsum : ∑ ω, μ ω / mass μ F ω ≤ T.card := by
    rw [← sum_fiberwise_of_maps_to (g := F) (t := T) (fun ω _ => hT ω)]
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun t _ => ?_
    by_cases hne : ∃ ω, F ω = t
    · obtain ⟨ω₀, h₀⟩ := hne
      have : ∀ ω ∈ univ.filter (fun ω => F ω = t), μ ω / mass μ F ω = μ ω / mass μ F ω₀ :=
        fun ω hω => by rw [mass_eq_of F ((mem_filter.1 hω).2.trans h₀.symm)]
      rw [sum_congr rfl this, ← sum_div]
      have : ∑ ω ∈ univ.filter (fun ω => F ω = t), μ ω = mass μ F ω₀ := by
        unfold mass; rw [sum_filter]; simp [h₀]
      rw [this]; simp only [Nat.cast_one]
      rcases (mass_nonneg hμ F ω₀).lt_or_eq with hp | hz
      · rw [div_self hp.ne']
      · rw [← hz]; simp
    · push Not at hne
      rw [sum_eq_zero fun ω hω => absurd (mem_filter.1 hω).2 (hne ω)]; simp
  -- termwise: -log m ≤ log |T| + (1/(m|T|) - 1)
  have hterm : ∀ ω, μ ω * -Real.log (mass μ F ω) ≤
      μ ω * Real.log T.card + (μ ω / mass μ F ω / T.card - μ ω) := by
    intro ω
    rcases (hμ ω).lt_or_eq with hp | hz
    · have hm := hp.trans_le (self_le_mass hμ F ω)
      have hx : 0 < 1 / (mass μ F ω * T.card) := by positivity
      have := Real.log_le_sub_one_of_pos hx
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hm.ne' hTpos.ne']
        at this
      have e : μ ω / mass μ F ω / T.card = μ ω * (1 / (mass μ F ω * T.card)) := by
        field_simp
      rw [e]; nlinarith
    · simp [← hz]
  have := sum_le_sum fun ω (_ : ω ∈ univ) => hterm ω
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, ← sum_div] at this
  unfold ent
  rw [neg_eq_neg_one_mul, mul_sum]
  have e2 : ∀ ω, -1 * (μ ω * Real.log (mass μ F ω)) = μ ω * -Real.log (mass μ F ω) :=
    fun ω => by ring
  simp_rw [e2]
  have : (∑ ω, μ ω / mass μ F ω) / T.card ≤ 1 := by
    rw [div_le_one hTpos]; exact hsum
  linarith

/-- Relative entropy of the laws of `F` under `μ` and `ν` (in nats). -/
def kl (μ ν : Ω → ℝ) {α : Type*} (F : Ω → α) : ℝ :=
  ∑ ω, μ ω * Real.log (mass μ F ω / mass ν F ω)

/-- Data processing: coarsening a variable cannot increase the relative entropy. -/
theorem kl_le_of_finer {ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hac : ∀ ω, 0 < μ ω → 0 < ν ω) {α β : Type*} {F : Ω → α} {G : Ω → β}
    (h : ∀ ω ω', F ω = F ω' → G ω = G ω') : kl μ ν G ≤ kl μ ν F := by
  set mF := mass μ F
  set nF := mass ν F
  set mG := mass μ G
  set nG := mass ν G
  have hratio : ∑ ω, μ ω * (nF ω * mG ω / (mF ω * nG ω)) ≤ ∑ ω, μ ω := by
    -- expand nF and mG
    have expand : ∀ ω, μ ω * (nF ω * mG ω / (mF ω * nG ω)) =
        ∑ ω₁, ∑ ω₂, ν ω₁ * μ ω₂ *
          (if F ω₁ = F ω ∧ G ω₂ = G ω then μ ω / (mF ω * nG ω) else 0) := by
      intro ω
      have hmm : nF ω * mG ω = ∑ ω₁, ∑ ω₂, (if F ω₁ = F ω then ν ω₁ else 0) *
          (if G ω₂ = G ω then μ ω₂ else 0) := by
        simp only [nF, mG, mass, sum_mul_sum]
      rw [hmm, sum_div, mul_sum]
      refine sum_congr rfl fun ω₁ _ => ?_
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun ω₂ _ => ?_
      by_cases h1 : F ω₁ = F ω <;> by_cases h2 : G ω₂ = G ω <;> simp [h1, h2] <;> ring
    simp_rw [expand]
    rw [sum_comm]
    have inner : ∀ ω₁, ∑ ω, ∑ ω₂, ν ω₁ * μ ω₂ *
        (if F ω₁ = F ω ∧ G ω₂ = G ω then μ ω / (mF ω * nG ω) else 0) ≤
        ∑ ω₂, ν ω₁ * μ ω₂ * (if G ω₂ = G ω₁ then 1 / nG ω₁ else 0) := by
      intro ω₁
      rw [sum_comm]
      refine sum_le_sum fun ω₂ _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν _) (hμ _))
      by_cases hG : G ω₂ = G ω₁
      · rw [if_pos hG]
        have : ∑ ω, (if F ω₁ = F ω ∧ G ω₂ = G ω then μ ω / (mF ω * nG ω) else 0) =
            (∑ ω, if F ω = F ω₁ then μ ω else 0) / (mF ω₁ * nG ω₁) := by
          rw [sum_div]
          refine sum_congr rfl fun ω _ => ?_
          by_cases hf : F ω₁ = F ω
          · have hg : G ω₂ = G ω := hG.trans (h _ _ hf)
            have e1 : mF ω = mF ω₁ := mass_eq_of F hf.symm
            have e2 : nG ω = nG ω₁ := mass_eq_of G (h _ _ hf).symm
            rw [if_pos ⟨hf, hg⟩, if_pos hf.symm, e1, e2]
          · rw [if_neg (fun h' => hf h'.1), if_neg (fun h' => hf h'.symm), zero_div]
        rw [this]
        change mF ω₁ / (mF ω₁ * nG ω₁) ≤ 1 / nG ω₁
        rcases (mass_nonneg hμ F ω₁).lt_or_eq with hp | hz
        · rw [div_mul_eq_div_div, div_self hp.ne']
        · have hz' : mF ω₁ = 0 := hz.symm
          rw [hz']; simp only [zero_div]
          exact div_nonneg zero_le_one (mass_nonneg hν G ω₁)
      · have : ∀ ω, ¬ (F ω₁ = F ω ∧ G ω₂ = G ω) :=
          fun ω h' => hG (h'.2.trans (h _ _ h'.1).symm)
        simp only [this, ite_false, sum_const_zero, if_neg hG, le_refl]
    calc _ ≤ ∑ ω₁, ∑ ω₂, ν ω₁ * μ ω₂ * (if G ω₂ = G ω₁ then 1 / nG ω₁ else 0) :=
          sum_le_sum fun ω₁ _ => inner ω₁
      _ = ∑ ω₂, μ ω₂ * ((∑ ω₁, if G ω₁ = G ω₂ then ν ω₁ else 0) * (1 / nG ω₂)) := by
          rw [sum_comm]
          refine sum_congr rfl fun ω₂ _ => ?_
          rw [sum_mul, mul_sum]
          refine sum_congr rfl fun ω₁ _ => ?_
          by_cases hg : G ω₂ = G ω₁
          · have e : nG ω₁ = nG ω₂ := mass_eq_of G hg.symm
            rw [if_pos hg, if_pos hg.symm, e]; ring
          · rw [if_neg hg, if_neg (fun h' => hg h'.symm)]; ring
      _ ≤ ∑ ω, μ ω := by
          refine sum_le_sum fun ω _ => ?_
          change μ ω * (nG ω * (1 / nG ω)) ≤ μ ω
          rcases (hμ ω).lt_or_eq with hp | hz
          · have : 0 < nG ω := (hac ω hp).trans_le (self_le_mass hν G ω)
            rw [mul_one_div_cancel this.ne', mul_one]
          · simp [← hz]
  have hterm : ∀ ω, μ ω * (1 - nF ω * mG ω / (mF ω * nG ω)) ≤
      μ ω * (Real.log (mF ω / nF ω) - Real.log (mG ω / nG ω)) := by
    intro ω
    rcases (hμ ω).lt_or_eq with hp | hz
    · have pF : 0 < mF ω := hp.trans_le (self_le_mass hμ F ω)
      have pG : 0 < mG ω := hp.trans_le (self_le_mass hμ G ω)
      have qF : 0 < nF ω := (hac ω hp).trans_le (self_le_mass hν F ω)
      have qG : 0 < nG ω := (hac ω hp).trans_le (self_le_mass hν G ω)
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      have hx : 0 < mF ω * nG ω / (nF ω * mG ω) := by positivity
      have hl := Real.one_sub_inv_le_log_of_pos hx
      rw [inv_div] at hl
      have : Real.log (mF ω * nG ω / (nF ω * mG ω)) =
          Real.log (mF ω / nF ω) - Real.log (mG ω / nG ω) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      linarith
    · simp [← hz]
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hterm ω
  simp only [mul_sub, mul_one, sum_sub_distrib] at hsum
  unfold kl
  linarith

/-- Relative entropy is nonnegative when the reference has no more mass. -/
theorem kl_nonneg {ν : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (hν : ∀ ω, 0 ≤ ν ω)
    (hac : ∀ ω, 0 < μ ω → 0 < ν ω) (hle : ∑ ω, ν ω ≤ ∑ ω, μ ω) {α : Type*} (F : Ω → α) :
    0 ≤ kl μ ν F := by
  have := kl_le_of_finer hμ hν hac (F := F) (G := fun _ => ()) (fun _ _ _ => rfl)
  have hconst : kl μ ν (fun _ : Ω => ()) =
      (∑ ω, μ ω) * Real.log ((∑ ω, μ ω) / ∑ ω, ν ω) := by
    unfold kl mass; simp [sum_mul]
  rw [hconst] at this
  refine le_trans ?_ this
  rcases (sum_nonneg fun ω (_ : ω ∈ univ) => hμ ω).lt_or_eq with hp | hz
  · obtain ⟨ω, hω⟩ : ∃ ω, 0 < μ ω := by
      by_contra hc; push Not at hc
      have := sum_nonpos fun ω (_ : ω ∈ univ) => hc ω; linarith
    have hn : 0 < ∑ ω, ν ω :=
      (hac ω hω).trans_le (single_le_sum (fun ω _ => hν ω) (mem_univ ω))
    exact mul_nonneg hp.le (Real.log_nonneg ((one_le_div hn).2 hle))
  · rw [← hz]; simp

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
