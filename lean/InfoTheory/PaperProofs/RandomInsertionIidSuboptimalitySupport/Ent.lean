import Mathlib

/-! # Entropy on a finite weighted space

A finite type `Ω` carries nonnegative weights `μ`. A random variable is any function out of `Ω`.
`ent μ F` is the Shannon entropy (in nats) of `F`, written as `-∑ μ ω log P(F = F ω)`.
Weights need not sum to one; all inequalities below hold for nonnegative weights. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {Ω : Type*} [Fintype Ω]

/-- Mass of the class of `ω` under the variable `F`. -/
def mass (μ : Ω → ℝ) {α : Type*} (F : Ω → α) (ω : Ω) : ℝ :=
  ∑ ω', if F ω' = F ω then μ ω' else 0

/-- Entropy in nats. -/
def ent (μ : Ω → ℝ) {α : Type*} (F : Ω → α) : ℝ :=
  -∑ ω, μ ω * Real.log (mass μ F ω)

/-- Conditional entropy `H(F | G)` in nats. -/
def cent (μ : Ω → ℝ) {α β : Type*} (F : Ω → α) (G : Ω → β) : ℝ :=
  ent μ (fun ω => (F ω, G ω)) - ent μ G

variable {μ : Ω → ℝ}

theorem mass_nonneg (hμ : ∀ ω, 0 ≤ μ ω) {α : Type*} (F : Ω → α) (ω : Ω) :
    0 ≤ mass μ F ω :=
  sum_nonneg fun ω' _ => by split_ifs <;> simp [hμ]

theorem self_le_mass (hμ : ∀ ω, 0 ≤ μ ω) {α : Type*} (F : Ω → α) (ω : Ω) :
    μ ω ≤ mass μ F ω := by
  unfold mass
  have : (if F ω = F ω then μ ω else 0) = μ ω := by simp
  rw [← this]
  exact single_le_sum (f := fun ω' => if F ω' = F ω then μ ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [hμ]) (mem_univ ω)

theorem mass_eq_of {α : Type*} (F : Ω → α) {ω ω' : Ω} (h : F ω = F ω') :
    mass μ F ω = mass μ F ω' := by
  unfold mass; rw [h]

/-- Masses only depend on the partition. -/
theorem mass_congr {α β : Type*} {F : Ω → α} {G : Ω → β}
    (h : ∀ ω ω', F ω = F ω' ↔ G ω = G ω') : mass μ F = mass μ G := by
  funext ω; unfold mass
  exact sum_congr rfl fun ω' _ => by rw [if_congr (h ω' ω) rfl rfl]

theorem ent_congr {α β : Type*} {F : Ω → α} {G : Ω → β}
    (h : ∀ ω ω', F ω = F ω' ↔ G ω = G ω') : ent μ F = ent μ G := by
  unfold ent; rw [mass_congr h]

theorem mass_le_of_finer (hμ : ∀ ω, 0 ≤ μ ω) {α β : Type*} {F : Ω → α} {G : Ω → β}
    (h : ∀ ω ω', G ω = G ω' → F ω = F ω') (ω : Ω) : mass μ G ω ≤ mass μ F ω := by
  unfold mass
  refine sum_le_sum fun ω' _ => ?_
  by_cases hg : G ω' = G ω
  · simp [hg, h _ _ hg]
  · simp only [hg, if_false]; split_ifs <;> simp [hμ]

/-- A finer variable has larger entropy. -/
theorem ent_le_of_finer (hμ : ∀ ω, 0 ≤ μ ω) {α β : Type*} {F : Ω → α} {G : Ω → β}
    (h : ∀ ω ω', G ω = G ω' → F ω = F ω') : ent μ F ≤ ent μ G := by
  unfold ent
  rw [neg_le_neg_iff]
  refine sum_le_sum fun ω _ => ?_
  rcases (hμ ω).lt_or_eq with hp | hz
  · have h1 : 0 < mass μ G ω := hp.trans_le (self_le_mass hμ G ω)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h1 (mass_le_of_finer hμ h ω)) hp.le
  · simp [← hz]

theorem cent_nonneg (hμ : ∀ ω, 0 ≤ μ ω) {α β : Type*} (F : Ω → α) (G : Ω → β) :
    0 ≤ cent μ F G := by
  unfold cent
  have := ent_le_of_finer hμ (F := G) (G := fun ω => (F ω, G ω))
    (fun ω ω' h => (Prod.mk.inj h).2)
  linarith

/-- Tower property: replacing a function by its class average does not change the integral. -/
theorem sum_tower (hμ : ∀ ω, 0 ≤ μ ω) {β : Type*} (G : Ω → β) (ψ : Ω → ℝ) :
    ∑ ω, μ ω * ψ ω =
      ∑ ω, μ ω * ((∑ ω', if G ω' = G ω then μ ω' * ψ ω' else 0) / mass μ G ω) := by
  have key : ∀ ω', ∑ ω, μ ω * ((if G ω' = G ω then μ ω' * ψ ω' else 0) / mass μ G ω)
      = μ ω' * ψ ω' := by
    intro ω'
    have : ∀ ω, μ ω * ((if G ω' = G ω then μ ω' * ψ ω' else 0) / mass μ G ω) =
        (if G ω = G ω' then μ ω else 0) * (μ ω' * ψ ω' / mass μ G ω') := by
      intro ω
      by_cases hg : G ω = G ω'
      · simp [hg, mass_eq_of G hg]
      · have : ¬ G ω' = G ω := fun h => hg h.symm
        simp [hg, this]
    simp_rw [this, ← sum_mul]
    change mass μ G ω' * (μ ω' * ψ ω' / mass μ G ω') = μ ω' * ψ ω'
    rcases (hμ ω').lt_or_eq with hp | hz
    · have : 0 < mass μ G ω' := hp.trans_le (self_le_mass hμ G ω')
      field_simp
    · simp [← hz]
  have : ∀ ω, μ ω * ((∑ ω', if G ω' = G ω then μ ω' * ψ ω' else 0) / mass μ G ω) =
      ∑ ω', μ ω * ((if G ω' = G ω then μ ω' * ψ ω' else 0) / mass μ G ω) := by
    intro ω; rw [← mul_sum, sum_div]
  simp_rw [this]
  rw [sum_comm]
  exact (sum_congr rfl fun ω' _ => key ω').symm

/-- Generalized submodularity of entropy on partitions. -/
theorem ent_submod (hμ : ∀ ω, 0 ≤ μ ω) {α β γ δ : Type*}
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) (D : Ω → δ)
    (hC : ∀ ω ω', C ω = C ω' ↔ (A ω = A ω' ∧ B ω = B ω'))
    (hDA : ∀ ω ω', A ω = A ω' → D ω = D ω')
    (hDB : ∀ ω ω', B ω = B ω' → D ω = D ω') :
    ent μ C + ent μ D ≤ ent μ A + ent μ B := by
  set mA := mass μ A
  set mB := mass μ B
  set mC := mass μ C
  set mD := mass μ D
  -- the ratio bound
  have hratio : ∑ ω, μ ω * (mA ω * mB ω / (mC ω * mD ω)) ≤ ∑ ω, μ ω := by
    have expand : ∀ ω, μ ω * (mA ω * mB ω / (mC ω * mD ω)) =
        ∑ ω₁, ∑ ω₂, μ ω₁ * μ ω₂ *
          (if A ω₁ = A ω ∧ B ω₂ = B ω then μ ω / (mC ω * mD ω) else 0) := by
      intro ω
      have hmm : mA ω * mB ω = ∑ ω₁, ∑ ω₂, (if A ω₁ = A ω then μ ω₁ else 0) *
          (if B ω₂ = B ω then μ ω₂ else 0) := by
        simp only [mA, mB, mass, sum_mul_sum]
      rw [hmm, sum_div, mul_sum]
      refine sum_congr rfl fun ω₁ _ => ?_
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun ω₂ _ => ?_
      by_cases h1 : A ω₁ = A ω <;> by_cases h2 : B ω₂ = B ω <;> simp [h1, h2] <;> ring
    simp_rw [expand]
    rw [sum_comm]
    have inner : ∀ ω₁, ∑ ω, ∑ ω₂, μ ω₁ * μ ω₂ *
        (if A ω₁ = A ω ∧ B ω₂ = B ω then μ ω / (mC ω * mD ω) else 0) ≤
        ∑ ω₂, μ ω₁ * μ ω₂ * (if D ω₂ = D ω₁ then 1 / mD ω₁ else 0) := by
      intro ω₁
      rw [sum_comm]
      refine sum_le_sum fun ω₂ _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ _) (hμ _))
      -- the set S = {ω | A ω₁ = A ω ∧ B ω₂ = B ω}
      by_cases hS : ∃ ω₀, A ω₁ = A ω₀ ∧ B ω₂ = B ω₀
      · obtain ⟨ω₀, h1, h2⟩ := hS
        have hD : D ω₂ = D ω₁ := (hDB _ _ h2).trans (hDA _ _ h1).symm
        rw [if_pos hD]
        have hcls : ∀ ω, (A ω₁ = A ω ∧ B ω₂ = B ω) ↔ C ω = C ω₀ := by
          intro ω; rw [hC]; constructor
          · rintro ⟨a, b⟩; exact ⟨a.symm.trans h1, b.symm.trans h2⟩
          · rintro ⟨a, b⟩; exact ⟨h1.trans a.symm, h2.trans b.symm⟩
        have hmC : ∀ ω, (A ω₁ = A ω ∧ B ω₂ = B ω) → mC ω = mC ω₀ :=
          fun ω h => mass_eq_of C ((hcls ω).1 h)
        have hmD : ∀ ω, (A ω₁ = A ω ∧ B ω₂ = B ω) → mD ω = mD ω₁ :=
          fun ω h => mass_eq_of D (hDA _ _ h.1).symm
        have : ∑ ω, (if A ω₁ = A ω ∧ B ω₂ = B ω then μ ω / (mC ω * mD ω) else 0) =
            (∑ ω, if C ω = C ω₀ then μ ω else 0) / (mC ω₀ * mD ω₁) := by
          rw [sum_div]
          refine sum_congr rfl fun ω _ => ?_
          by_cases h : A ω₁ = A ω ∧ B ω₂ = B ω
          · rw [if_pos h, if_pos ((hcls ω).1 h), hmC ω h, hmD ω h]
          · rw [if_neg h, if_neg (fun h' => h ((hcls ω).2 h')), zero_div]
        rw [this]
        change mC ω₀ / (mC ω₀ * mD ω₁) ≤ 1 / mD ω₁
        rcases (mass_nonneg hμ C ω₀).lt_or_eq with hp | hz
        · rw [div_mul_eq_div_div, div_self hp.ne']
        · have hz' : mC ω₀ = 0 := hz.symm
          rw [hz']; simp only [zero_div]
          exact div_nonneg zero_le_one (mass_nonneg hμ D ω₁)
      · push Not at hS
        have : ∀ ω, ¬ (A ω₁ = A ω ∧ B ω₂ = B ω) := fun ω h => hS ω h.1 h.2
        simp only [this, ite_false, sum_const_zero]
        split_ifs
        · exact div_nonneg zero_le_one (mass_nonneg hμ D ω₁)
        · exact le_rfl
    calc _ ≤ ∑ ω₁, ∑ ω₂, μ ω₁ * μ ω₂ * (if D ω₂ = D ω₁ then 1 / mD ω₁ else 0) :=
          sum_le_sum fun ω₁ _ => inner ω₁
      _ = ∑ ω₁, μ ω₁ * (mD ω₁ * (1 / mD ω₁)) := by
          refine sum_congr rfl fun ω₁ _ => ?_
          simp only [mD, mass, sum_mul, mul_sum]
          refine sum_congr rfl fun ω₂ _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ ω, μ ω := by
          refine sum_le_sum fun ω₁ _ => ?_
          rcases (hμ ω₁).lt_or_eq with hp | hz
          · have : 0 < mD ω₁ := hp.trans_le (self_le_mass hμ D ω₁)
            rw [mul_one_div_cancel this.ne', mul_one]
          · simp [← hz]
  -- the logarithmic inequality termwise
  have hterm : ∀ ω, μ ω * (1 - mA ω * mB ω / (mC ω * mD ω)) ≤
      μ ω * (Real.log (mC ω) + Real.log (mD ω) - Real.log (mA ω) - Real.log (mB ω)) := by
    intro ω
    rcases (hμ ω).lt_or_eq with hp | hz
    · have pA : 0 < mA ω := hp.trans_le (self_le_mass hμ A ω)
      have pB : 0 < mB ω := hp.trans_le (self_le_mass hμ B ω)
      have pC : 0 < mC ω := hp.trans_le (self_le_mass hμ C ω)
      have pD : 0 < mD ω := hp.trans_le (self_le_mass hμ D ω)
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      have hx : 0 < mC ω * mD ω / (mA ω * mB ω) := by positivity
      have hl := Real.one_sub_inv_le_log_of_pos hx
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul pC.ne' pD.ne',
        Real.log_mul pA.ne' pB.ne', inv_div] at hl
      linarith
    · simp [← hz]
  have hsum := sum_le_sum fun ω (_ : ω ∈ univ) => hterm ω
  simp only [mul_sub, mul_one, sum_sub_distrib] at hsum
  unfold ent
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at hsum ⊢
  linarith

/-- Conditioning on a finer variable reduces conditional entropy. -/
theorem cent_le_of_finer (hμ : ∀ ω, 0 ≤ μ ω) {α β γ : Type*} (F : Ω → α) {G : Ω → β}
    {G' : Ω → γ} (h : ∀ ω ω', G' ω = G' ω' → G ω = G ω') :
    cent μ F G' ≤ cent μ F G := by
  unfold cent
  have := ent_submod hμ (fun ω => (F ω, G ω)) G' (fun ω => (F ω, G' ω)) G
    (fun ω ω' => by
      constructor
      · intro e; have e1 := (Prod.mk.inj e).1; have e2 := (Prod.mk.inj e).2
        exact ⟨by rw [e1, h _ _ e2], e2⟩
      · rintro ⟨e1, e2⟩; rw [(Prod.mk.inj e1).1, e2])
    (fun ω ω' e => (Prod.mk.inj e).2) h
  linarith

/-- Conditional entropies only depend on the partitions. -/
theorem cent_congr {α α' β β' : Type*} {F : Ω → α} {F' : Ω → α'} {G : Ω → β} {G' : Ω → β'}
    (hG : ∀ ω ω', G ω = G ω' ↔ G' ω = G' ω')
    (hFG : ∀ ω ω', (F ω = F ω' ∧ G ω = G ω') ↔ (F' ω = F' ω' ∧ G' ω = G' ω')) :
    cent μ F G = cent μ F' G' := by
  unfold cent
  rw [ent_congr (G := G') hG, ent_congr (F := fun ω => (F ω, G ω)) (G := fun ω => (F' ω, G' ω))]
  intro ω ω'; simp only [Prod.mk.injEq]; exact hFG ω ω'

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
