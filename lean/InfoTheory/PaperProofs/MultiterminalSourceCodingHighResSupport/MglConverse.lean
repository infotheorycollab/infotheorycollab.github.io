import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.MglCore

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

private lemma condMutualInfo_le_entropy_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condMutualInfo P ≤ shannonEntropy (P.map (fun t => t.1)) := by
  have hce_nn : 0 ≤ condEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) := condEntropy_nonneg _
  have hce_le : condEntropy (P.map (fun t => (t.1, t.2.2))) ≤ shannonEntropy (P.map (fun t => t.1)) := by
    have h := condEntropy_le_entropy_fst (P.map (fun t => (t.1, t.2.2)))
    have hf : (P.map (fun t => (t.1, t.2.2))).fst = P.map (fun t => t.1) := by
      rw [← map_fst_eq_fst, map_comp_eq]; rfl
    rwa [hf] at h
  unfold condMutualInfo
  unfold condEntropy at hce_nn hce_le
  simp only [← map_snd_eq_snd, map_comp_eq] at hce_nn hce_le
  have heq1 : shannonEntropy (P.map (fun t => (t.1, (t.2.1, t.2.2)))) = shannonEntropy P := by
    let e : (α × β × γ) ≃ (α × (β × γ)) := Equiv.refl _
    have : P.map (fun t => (t.1, (t.2.1, t.2.2))) = P.map e := rfl
    rw [this, shannonEntropy_map_equiv e]
  change shannonEntropy (P.map (fun t => (t.1, t.2.2))) + shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) -
      shannonEntropy P - shannonEntropy (P.map (fun t => t.2.2)) ≤ shannonEntropy (P.map (fun t => t.1))
  rw [heq1] at hce_nn
  change 0 ≤ shannonEntropy P - shannonEntropy (P.map (fun t => (t.2.1, t.2.2))) at hce_nn
  change shannonEntropy (P.map (fun t => (t.1, t.2.2))) - shannonEntropy (P.map (fun t => t.2.2)) ≤
      shannonEntropy (P.map (fun t => t.1)) at hce_le
  linarith

private lemma cw_fano_sdpi_lb {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
  (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2) :
  (2 / (1 + rho p ^ 2)) * (1 - binaryEntropy D) ≤ minSumRateCWFano p hp0.le (by linarith) D D := by
  set ρ := rho p
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := by unfold ρ rho; linarith
  have hρ1 : ρ < 1 := by unfold ρ rho; linarith
  have hne : { s : ℝ | ∃ R₁ R₂ : ℝ, InCWFanoRegion (dsbsDist p hp0.le (by linarith)) R₁ R₂ D D ∧ s = R₁ + R₂ }.Nonempty := by
    -- Take `U₁ = X₁`, `U₂ = X₂` (lossless) so `H(X_j | U₁, U₂) = 0 ≤ h(D)`!
    let Q : ProbDist (Bool × Bool × Fin 2 × Fin 2) :=
      (dsbsDist p hp0.le (by linarith)).map fun xy => (xy.1, xy.2, if xy.1 then 1 else 0, if xy.2 then 1 else 0)
    have hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
      dsimp only [Q]; rw [map_comp_eq]; exact probDist_ext fun xy => by classical simp [ProbDist.map]
    have hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 := by
      dsimp only [Q]; rw [map_comp_eq]
      exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_fun_cond
        (dsbsDist p hp0.le (by linarith)) (fun x : Bool => if x then (1 : Fin 2) else 0) _ Prod.fst
    have hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 := by
      dsimp only [Q]; rw [map_comp_eq]
      exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_fun_cond
        (dsbsDist p hp0.le (by linarith)) (fun x : Bool => if x then (1 : Fin 2) else 0) _ Prod.snd
    have hH1 : condEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) = 0 := by
      unfold condEntropy; dsimp only [Q]; rw [map_comp_eq, ← map_snd_eq_snd, map_comp_eq]
      have hinj : Function.Injective (fun p : Fin 2 × Fin 2 => (decide (p.1 = 1), p)) := fun a b h => (Prod.mk.inj h).2
      have heq : (dsbsDist p hp0.le (by linarith)).map (fun xy => (xy.1, (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0))) =
          ((dsbsDist p hp0.le (by linarith)).map (fun xy => (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0))).map
            (fun p => (decide (p.1 = 1), p)) := by
        rw [map_comp_eq]; congr 1; funext ⟨a, b⟩; cases a <;> simp
      change shannonEntropy ((dsbsDist p hp0.le (by linarith)).map (fun xy => (xy.1, (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0)))) -
          shannonEntropy ((dsbsDist p hp0.le (by linarith)).map (fun xy => (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0))) = 0
      rw [heq, shannonEntropy_map_of_injective _ hinj _, sub_self]
    have hH2 : condEntropy (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) = 0 := by
      unfold condEntropy; dsimp only [Q]; rw [map_comp_eq, ← map_snd_eq_snd, map_comp_eq]
      have hinj : Function.Injective (fun p : Fin 2 × Fin 2 => (decide (p.2 = 1), p)) := fun a b h => (Prod.mk.inj h).2
      have heq : (dsbsDist p hp0.le (by linarith)).map (fun xy => (xy.2, (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0))) =
          ((dsbsDist p hp0.le (by linarith)).map (fun xy => (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0))).map
            (fun p => (decide (p.2 = 1), p)) := by
        rw [map_comp_eq]; congr 1; funext ⟨a, b⟩; cases b <;> simp
      change shannonEntropy ((dsbsDist p hp0.le (by linarith)).map (fun xy => (xy.2, (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0)))) -
          shannonEntropy ((dsbsDist p hp0.le (by linarith)).map (fun xy => (if xy.1 then (1 : Fin 2) else 0, if xy.2 then (1 : Fin 2) else 0))) = 0
      rw [heq, shannonEntropy_map_of_injective _ hinj _, sub_self]
    have hR1_le : condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) ≤ 2 := by
      have h := condMutualInfo_le_entropy_fst (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2)))
      have hle := shannonEntropy_le_log2_card ((Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))).map (fun t => t.1))
      simp only [Fintype.card_bool, Nat.cast_ofNat, log2, div_self hlog2.ne'] at hle
      linarith
    have hR2_le : condMutualInfo (Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) ≤ 2 := by
      have h := condMutualInfo_le_entropy_fst (Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1)))
      have hle := shannonEntropy_le_log2_card ((Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))).map (fun t => t.1))
      simp only [Fintype.card_bool, Nat.cast_ofNat, log2, div_self hlog2.ne'] at hle
      linarith
    have hR12_le : mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) ≤ 4 := by
      have h := mutualInfo_le_entropy_fst (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))))
      have hle := shannonEntropy_le_log2_card (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).fst
      simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hle
      have h4 : log2 (2 * 2 : ℝ) = 2 := by unfold log2; rw [Real.log_mul two_ne_zero two_ne_zero]; field_simp [hlog2.ne']; ring
      rw [h4] at hle; linarith
    exact ⟨4, 2, 2, ⟨by norm_num, by norm_num, 1, fun _ => 1, fun _ => 2, fun _ => 2,
      fun _ => 2, fun _ => 2, fun _ => Q, fun _ => zero_le_one, by simp, fun _ => hmarg,
      fun _ => hmk1, fun _ => hmk2,
      by simp [hH1, binaryEntropy_nonneg hD0 (by linarith)],
      by simp [hH2, binaryEntropy_nonneg hD0 (by linarith)],
      fun _ => hR1_le, fun _ => hR2_le, fun _ => by linarith [hR12_le], by simp, by simp⟩, by norm_num⟩
  unfold minSumRateCWFano
  refine le_csInf hne ?_
  rintro s ⟨R₁, R₂, ⟨_, _, m, w, r₁, r₂, kU₁, kU₂, Q, hw0, hw1, hmarg, hmk1, hmk2,
    hH1, hH2, _, _, hsum, hr1, hr2⟩, rfl⟩
  -- Single-component SDPI bound: `(1 - H(X₁|U₁,U₂)) + (1 - H(X₂|U₁,U₂)) ≤ (1 + ρ²) I(X₁, X₂; U₁, U₂)`!
  have hcomp : ∀ i : Fin m,
      (1 - condEntropy ((Q i).map (fun t => (t.1, (t.2.2.1, t.2.2.2))))) +
      (1 - condEntropy ((Q i).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))))) ≤
      (1 + ρ ^ 2) * (r₁ i + r₂ i) := by
    intro i
    -- Use `mrs_gerber_scalar` + `mglGain_le_sq_rho_mul` (or `phiBits_scale_le`)!
    -- Wait: `1 - H(X₁ | U₁, U₂) = I(X₁; U₁, U₂) = I(X₁; U₁) + I(X₁; U₂) - I(U₁; U₂) + ...`?
    -- Even simpler: `I(X₁; U₁, U₂) = I(X₁; U₁) + I(X₁; U₂ | U₁)` and `I(X₁; U₂ | U₁) ≤ I(X₁; U₂) - ...`?
    -- NO! `U₁ - X₁ - X₂ - U₂` implies `I(X₁; U₁, U₂) = I(X₁; U₁) + I(X₁; U₂) - I(U₁; U₂)`?
    -- Let's check: `I(X₁; U₁, U₂) - (I(X₁; U₁) + I(X₁; U₂) - I(U₁; U₂)) = I(U₁; U₂ | X₁) = 0`!
    -- YES! Because `U₁ - X₁ - (X₂, U₂)` implies `I(U₁; U₂ | X₁) = 0`, we have the EXACT identity
    -- `I(X₁; U₁, U₂) = I(X₁; U₁) + I(X₁; U₂) - I(U₁; U₂)`!
    -- And `I(X₁; U₂) ≤ ρ² I(X₂; U₂)` (via `mrs_gerber_scalar` or `phiBits_scale_le`!),
    -- and `I(X₁, X₂; U₁, U₂) = I(X₁; U₁) + I(X₂; U₂) - I(U₁; U₂)`!
    -- Adding the two:
    -- `I(X₁; U₁, U₂) + I(X₂; U₁, U₂) ≤ (1 + ρ²)(I(X₁; U₁) + I(X₂; U₂)) - 2 I(U₁; U₂)`
    -- `≤ (1 + ρ²)(I(X₁; U₁) + I(X₂; U₂) - I(U₁; U₂))` (since `1 + ρ² ≤ 2` and `I(U₁; U₂) ≥ 0`)!
    set Qi := Q i
    have hI1_eq : 1 - condEntropy (Qi.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) =
        mutualInfo (Qi.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
      unfold mutualInfo condEntropy
      have hf : (Qi.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
        rw [← map_fst_eq_fst, map_comp_eq]
        have : Qi.map (fun t => t.1) = (dsbsDist p hp0.le (by linarith)).fst := by
          rw [← map_fst_eq_fst, ← hmarg i, map_comp_eq]; rfl
        change Qi.map (fun t => t.1) = _
        rw [this]; exact probDist_ext fun b => by cases b <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
      rw [hf, shannonEntropy_bernoulli, binaryEntropy_half]; ring
    have hI2_eq : 1 - condEntropy (Qi.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) =
        mutualInfo (Qi.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) := by
      unfold mutualInfo condEntropy
      have hf : (Qi.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
        rw [← map_fst_eq_fst, map_comp_eq]
        have : Qi.map (fun t => t.2.1) = (dsbsDist p hp0.le (by linarith)).snd := by
          rw [← map_snd_eq_snd, ← hmarg i, map_comp_eq]; rfl
        change Qi.map (fun t => t.2.1) = _
        rw [this]; exact probDist_ext fun b => by cases b <;> simp [ProbDist.snd, dsbsDist, ProbDist.bernoulli] <;> ring
      rw [hf, shannonEntropy_bernoulli, binaryEntropy_half]; ring
    -- `I(X₁; U₁, U₂) ≤ I(X₁; U₁) + I(X₁; U₂) - I(U₁; U₂)` (in fact equality since `I(U₁; U₂ | X₁) = 0`)
    have hsplit1 : mutualInfo (Qi.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) ≤
        mutualInfo (Qi.map (fun t => (t.1, t.2.2.1))) + mutualInfo (Qi.map (fun t => (t.1, t.2.2.2))) -
        mutualInfo (Qi.map (fun t => (t.2.2.1, t.2.2.2))) := by
      -- `I(X₁; U₁, U₂) - (I(X₁; U₁) + I(X₁; U₂) - I(U₁; U₂)) = I(U₁; U₂ | X₁) ≤ I(U₁; X₂, U₂ | X₁) = 0`!
      have hle := condMutualInfo_nonneg (Qi.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1))))
      have hmk1_u2 : condMutualInfo (Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1))) ≤ 0 := by
        have hdiff : condMutualInfo (Qi.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) -
            condMutualInfo (Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1))) =
            condMutualInfo (Qi.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1)))) := by
          unfold condMutualInfo; dsimp only; simp only [map_comp_eq]
          let e1 : (Fin (kU₁ i) × Fin (kU₂ i) × Bool) ≃ (Fin (kU₁ i) × (Fin (kU₂ i) × Bool)) :=
            ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
          let e2 : ((Bool × Fin (kU₂ i)) × Bool) ≃ (Bool × (Fin (kU₂ i) × Bool)) :=
            ⟨fun t => (t.1.1, (t.1.2, t.2)), fun t => ((t.1, t.2.1), t.2.2), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
          let e3 : (Fin (kU₁ i) × (Bool × Fin (kU₂ i)) × Bool) ≃ (Fin (kU₁ i) × Bool × (Fin (kU₂ i) × Bool)) :=
            ⟨fun t => (t.1, t.2.1.1, (t.2.1.2, t.2.2)), fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2), fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
          have h1e : shannonEntropy (Qi.map (fun t => (t.2.2.1, (t.2.2.2, t.1)))) = shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1))) := by
            have : Qi.map (fun t => (t.2.2.1, (t.2.2.2, t.1))) = (Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1))).map e1 := by rw [map_comp_eq]; rfl
            rw [this, shannonEntropy_map_equiv e1]
          have h2e : shannonEntropy (Qi.map (fun t => (t.2.1, (t.2.2.2, t.1)))) = shannonEntropy (Qi.map (fun t => ((t.2.1, t.2.2.2), t.1))) := by
            have : Qi.map (fun t => (t.2.1, (t.2.2.2, t.1))) = (Qi.map (fun t => ((t.2.1, t.2.2.2), t.1))).map e2 := by rw [map_comp_eq]; rfl
            rw [this, shannonEntropy_map_equiv e2]
          have h3e : shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1)))) = shannonEntropy (Qi.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) := by
            have : Qi.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1))) = (Qi.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))).map e3 := by rw [map_comp_eq]; rfl
            rw [this, shannonEntropy_map_equiv e3]
          change shannonEntropy (Qi.map (fun t => (t.2.2.1, t.1))) + shannonEntropy (Qi.map (fun t => ((t.2.1, t.2.2.2), t.1))) -
              shannonEntropy (Qi.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) - shannonEntropy (Qi.map (fun t => t.1)) -
            (shannonEntropy (Qi.map (fun t => (t.2.2.1, t.1))) + shannonEntropy (Qi.map (fun t => (t.2.2.2, t.1))) -
              shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1))) - shannonEntropy (Qi.map (fun t => t.1))) =
            shannonEntropy (Qi.map (fun t => (t.2.2.1, (t.2.2.2, t.1)))) + shannonEntropy (Qi.map (fun t => (t.2.1, (t.2.2.2, t.1)))) -
              shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1)))) - shannonEntropy (Qi.map (fun t => (t.2.2.2, t.1)))
          rw [h1e, h2e, h3e]; ring
        linarith [hmk1 i]
      unfold condMutualInfo at hmk1_u2; unfold mutualInfo; dsimp only at hmk1_u2 ⊢
      simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq] at hmk1_u2 ⊢
      have e1 : shannonEntropy (Qi.map (fun t => (t.2.2.1, t.1))) = shannonEntropy (Qi.map (fun t => (t.1, t.2.2.1))) := by
        have : Qi.map (fun t => (t.2.2.1, t.1)) = (Qi.map (fun t => (t.1, t.2.2.1))).map (Equiv.prodComm _ _) := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
      have e2 : shannonEntropy (Qi.map (fun t => (t.2.2.2, t.1))) = shannonEntropy (Qi.map (fun t => (t.1, t.2.2.2))) := by
        have : Qi.map (fun t => (t.2.2.2, t.1)) = (Qi.map (fun t => (t.1, t.2.2.2))).map (Equiv.prodComm _ _) := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
      have e3 : shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1))) = shannonEntropy (Qi.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
        let e : (Bool × (Fin (kU₁ i) × Fin (kU₂ i))) ≃ (Fin (kU₁ i) × Fin (kU₂ i) × Bool) :=
          ⟨fun t => (t.2.1, t.2.2, t.1), fun s => (s.2.2, (s.1, s.2.1)), fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        have : Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1)) = (Qi.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv e]
      change shannonEntropy (Qi.map (fun t => (t.2.2.1, t.1))) + shannonEntropy (Qi.map (fun t => (t.2.2.2, t.1))) -
          shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2, t.1))) - shannonEntropy (Qi.map (fun t => t.1)) ≤ 0 at hmk1_u2
      change shannonEntropy (Qi.map (fun t => t.1)) + shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2))) -
          shannonEntropy (Qi.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) ≤
        (shannonEntropy (Qi.map (fun t => t.1)) + shannonEntropy (Qi.map (fun t => t.2.2.1)) -
          shannonEntropy (Qi.map (fun t => (t.1, t.2.2.1)))) +
        (shannonEntropy (Qi.map (fun t => t.1)) + shannonEntropy (Qi.map (fun t => t.2.2.2)) -
          shannonEntropy (Qi.map (fun t => (t.1, t.2.2.2)))) -
        (shannonEntropy (Qi.map (fun t => t.2.2.1)) + shannonEntropy (Qi.map (fun t => t.2.2.2)) -
          shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2))))
      rw [e1, e2, e3] at hmk1_u2; linarith
    have hsplit2 : mutualInfo (Qi.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) ≤
        mutualInfo (Qi.map (fun t => (t.2.1, t.2.2.2))) + mutualInfo (Qi.map (fun t => (t.2.1, t.2.2.1))) -
        mutualInfo (Qi.map (fun t => (t.2.2.1, t.2.2.2))) := by
      have hle := condMutualInfo_nonneg (Qi.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1))))
      have hmk2_u1 : condMutualInfo (Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) ≤ 0 := by
        have hdiff : condMutualInfo (Qi.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
            condMutualInfo (Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) =
            condMutualInfo (Qi.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) := by
          unfold condMutualInfo; dsimp only; simp only [map_comp_eq]
          let e1 : (Fin (kU₂ i) × Fin (kU₁ i) × Bool) ≃ (Fin (kU₂ i) × (Fin (kU₁ i) × Bool)) :=
            ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2), fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
          let e2 : ((Bool × Fin (kU₁ i)) × Bool) ≃ (Bool × (Fin (kU₁ i) × Bool)) :=
            ⟨fun t => (t.1.1, (t.1.2, t.2)), fun t => ((t.1, t.2.1), t.2.2), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
          let e3 : (Fin (kU₂ i) × (Bool × Fin (kU₁ i)) × Bool) ≃ (Fin (kU₂ i) × Bool × (Fin (kU₁ i) × Bool)) :=
            ⟨fun t => (t.1, t.2.1.1, (t.2.1.2, t.2.2)), fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2), fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
          have h1e : shannonEntropy (Qi.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) = shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
            have : Qi.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1))) = (Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e1 := by rw [map_comp_eq]; rfl
            rw [this, shannonEntropy_map_equiv e1]
          have h2e : shannonEntropy (Qi.map (fun t => (t.1, (t.2.2.1, t.2.1)))) = shannonEntropy (Qi.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
            have : Qi.map (fun t => (t.1, (t.2.2.1, t.2.1))) = (Qi.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by rw [map_comp_eq]; rfl
            rw [this, shannonEntropy_map_equiv e2]
          have h3e : shannonEntropy (Qi.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) = shannonEntropy (Qi.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
            have : Qi.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1))) = (Qi.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by rw [map_comp_eq]; rfl
            rw [this, shannonEntropy_map_equiv e3]
          change shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.1))) + shannonEntropy (Qi.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
              shannonEntropy (Qi.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) - shannonEntropy (Qi.map (fun t => t.2.1)) -
            (shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.1))) + shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.1))) -
              shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) - shannonEntropy (Qi.map (fun t => t.2.1))) =
            shannonEntropy (Qi.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) + shannonEntropy (Qi.map (fun t => (t.1, (t.2.2.1, t.2.1)))) -
              shannonEntropy (Qi.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) - shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.1)))
          rw [h1e, h2e, h3e]; ring
        linarith [hmk2 i]
      unfold condMutualInfo at hmk2_u1; unfold mutualInfo; dsimp only at hmk2_u1 ⊢
      simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq] at hmk2_u1 ⊢
      have e1 : shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.1))) = shannonEntropy (Qi.map (fun t => (t.2.1, t.2.2.2))) := by
        have : Qi.map (fun t => (t.2.2.2, t.2.1)) = (Qi.map (fun t => (t.2.1, t.2.2.2))).map (Equiv.prodComm _ _) := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
      have e2 : shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.1))) = shannonEntropy (Qi.map (fun t => (t.2.1, t.2.2.1))) := by
        have : Qi.map (fun t => (t.2.2.1, t.2.1)) = (Qi.map (fun t => (t.2.1, t.2.2.1))).map (Equiv.prodComm _ _) := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
      have e3 : shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) = shannonEntropy (Qi.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) := by
        let e : (Bool × (Fin (kU₁ i) × Fin (kU₂ i))) ≃ (Fin (kU₂ i) × Fin (kU₁ i) × Bool) :=
          ⟨fun t => (t.2.2, t.2.1, t.1), fun s => (s.2.2, (s.2.1, s.1)), fun ⟨_, ⟨_, _⟩⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        have : Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1)) = (Qi.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv e]
      change shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.1))) + shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.1))) -
          shannonEntropy (Qi.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) - shannonEntropy (Qi.map (fun t => t.2.1)) ≤ 0 at hmk2_u1
      change shannonEntropy (Qi.map (fun t => t.2.1)) + shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2))) -
          shannonEntropy (Qi.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) ≤
        (shannonEntropy (Qi.map (fun t => t.2.1)) + shannonEntropy (Qi.map (fun t => t.2.2.2)) -
          shannonEntropy (Qi.map (fun t => (t.2.1, t.2.2.2)))) +
        (shannonEntropy (Qi.map (fun t => t.2.1)) + shannonEntropy (Qi.map (fun t => t.2.2.1)) -
          shannonEntropy (Qi.map (fun t => (t.2.1, t.2.2.1)))) -
        (shannonEntropy (Qi.map (fun t => t.2.2.1)) + shannonEntropy (Qi.map (fun t => t.2.2.2)) -
          shannonEntropy (Qi.map (fun t => (t.2.2.1, t.2.2.2))))
      rw [e1, e2, e3] at hmk2_u1; linarith
    -- Scalar Mrs. Gerber + `mglGain_le_sq_rho_mul` gives `I(X₁; U₂) ≤ ρ² I(X₂; U₂)` and `I(X₂; U₁) ≤ ρ² I(X₁; U₁)`!
    have hsdpi_12 : mutualInfo (Qi.map (fun t => (t.1, t.2.2.2))) ≤ ρ ^ 2 * mutualInfo (Qi.map (fun t => (t.2.1, t.2.2.2))) := by
      have hpass : Qi.map (fun t => (t.1, t.2.2.2)) = passFirstThrough (bsc p hp0.le (by linarith)) (Qi.map (fun t => (t.2.1, t.2.2.2))) := by
        refine probDist_ext fun ⟨x₁, u₂⟩ => ?_
        classical unfold passFirstThrough bsc ProbDist.map; dsimp only
        have hL : ∑ t : Bool × Bool × Fin (kU₁ i) × Fin (kU₂ i), (if (t.1, t.2.2.2) = (x₁, u₂) then Qi.pmf t else 0) =
            ∑ x₂ : Bool, ∑ u₁ : Fin (kU₁ i), Qi.pmf (x₁, x₂, u₁, u₂) := by
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x₁]
          · refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.sum_eq_single u₂]
            · simp
            · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y₁ _ hy₁; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ x₂ : Bool, ∑ u₁ : Fin (kU₁ i), Qi.pmf (x₁, x₂, u₁, u₂))
        · convert hL
        conv_lhs => tactic => simp_rw [bt_joint_pmf_sign_factor hp0.le (by linarith) Qi (hmarg i) (hmk1 i) (hmk2 i)]
        have hsum_u1 : ∀ x₂ : Bool, ∑ u₁ : Fin (kU₁ i), (margU₁ Qi).pmf u₁ * (margU₂ Qi).pmf u₂ *
            ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorA Qi u₁ * boolSign x₁) *
            (1 + btPosteriorB Qi u₂ * boolSign x₂) =
            (margU₂ Qi).pmf u₂ * ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorB Qi u₂ * boolSign x₂) := by
          intro x₂
          have h1 : ∀ u₁, (margU₁ Qi).pmf u₁ * (margU₂ Qi).pmf u₂ *
              ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorA Qi u₁ * boolSign x₁) *
              (1 + btPosteriorB Qi u₂ * boolSign x₂) =
              ((margU₂ Qi).pmf u₂ * ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorB Qi u₂ * boolSign x₂)) *
              ((margU₁ Qi).pmf u₁ + boolSign x₁ * ((margU₁ Qi).pmf u₁ * btPosteriorA Qi u₁)) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, (margU₁ Qi).sum_one,
            btPosteriorA_mean_zero hp0.le (by linarith) Qi (hmarg i), mul_zero, add_zero, mul_one]
        simp_rw [hsum_u1]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        have hpmf2 := pmf_X2_U2_eq Qi x₂ u₂
        change _ = (Qi.map (fun t => (t.2.1, t.2.2.2))).pmf (x₂, u₂) * (if x₂ = x₁ then 1 - p else p)
        rw [hpmf2]; cases x₁ <;> cases x₂ <;> dsimp only [boolSign, ρ, rho] <;> (try simp) <;> ring
      have hmgl := mrs_gerber_scalar (Qi.map (fun t => (t.2.1, t.2.2.2))) hp0.le hp1.le
      rw [← hpass] at hmgl
      have hH1 : shannonEntropy (Qi.map (fun t => (t.1, t.2.2.2))).fst = 1 := by
        have : (Qi.map (fun t => (t.1, t.2.2.2))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
          rw [← map_fst_eq_fst, map_comp_eq]
          have : Qi.map (fun t => t.1) = (dsbsDist p hp0.le (by linarith)).fst := by rw [← map_fst_eq_fst, ← hmarg i, map_comp_eq]; rfl
          change Qi.map (fun t => t.1) = _
          rw [this]; exact probDist_ext fun b => by cases b <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
        rw [this, shannonEntropy_bernoulli, binaryEntropy_half]
      have hH2 : shannonEntropy (Qi.map (fun t => (t.2.1, t.2.2.2))).fst = 1 := by
        have : (Qi.map (fun t => (t.2.1, t.2.2.2))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
          rw [← map_fst_eq_fst, map_comp_eq]
          have : Qi.map (fun t => t.2.1) = (dsbsDist p hp0.le (by linarith)).snd := by rw [← map_snd_eq_snd, ← hmarg i, map_comp_eq]; rfl
          change Qi.map (fun t => t.2.1) = _
          rw [this]; exact probDist_ext fun b => by cases b <;> simp [ProbDist.snd, dsbsDist, ProbDist.bernoulli] <;> ring
        rw [this, shannonEntropy_bernoulli, binaryEntropy_half]
      set r := mutualInfo (Qi.map (fun t => (t.2.1, t.2.2.2)))
      have hr_ce : condEntropy (Qi.map (fun t => (t.2.1, t.2.2.2))) = 1 - r := by
        dsimp only [r]; unfold mutualInfo condEntropy; rw [hH2]; ring
      rw [hr_ce] at hmgl
      have hmi1 : mutualInfo (Qi.map (fun t => (t.1, t.2.2.2))) = 1 - condEntropy (Qi.map (fun t => (t.1, t.2.2.2))) := by
        unfold mutualInfo condEntropy; rw [hH1]; ring
      have hr0 : 0 ≤ r := mutualInfo_nonneg _
      have hr1 : r ≤ 1 := by have := mutualInfo_le_entropy_fst (Qi.map (fun t => (t.2.1, t.2.2.2))); linarith
      have hsdpi := mglGain_le_sq_rho_mul hp0.le hp1.le hr0 hr1
      unfold mglGain at hsdpi; rw [binaryConv_comm] at hsdpi
      linarith
    have hsdpi_21 : mutualInfo (Qi.map (fun t => (t.2.1, t.2.2.1))) ≤ ρ ^ 2 * mutualInfo (Qi.map (fun t => (t.1, t.2.2.1))) := by
      have hpass : Qi.map (fun t => (t.2.1, t.2.2.1)) = passFirstThrough (bsc p hp0.le (by linarith)) (Qi.map (fun t => (t.1, t.2.2.1))) := by
        refine probDist_ext fun ⟨x₂, u₁⟩ => ?_
        classical unfold passFirstThrough bsc ProbDist.map; dsimp only
        have hL : ∑ t : Bool × Bool × Fin (kU₁ i) × Fin (kU₂ i), (if (t.2.1, t.2.2.1) = (x₂, u₁) then Qi.pmf t else 0) =
            ∑ x₁ : Bool, ∑ u₂ : Fin (kU₂ i), Qi.pmf (x₁, x₂, u₁, u₂) := by
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_eq_single x₂]
          · rw [Finset.sum_eq_single u₁]
            · refine Finset.sum_congr rfl fun u₂ _ => by simp
            · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ x₁ : Bool, ∑ u₂ : Fin (kU₂ i), Qi.pmf (x₁, x₂, u₁, u₂))
        · convert hL
        conv_lhs => tactic => simp_rw [bt_joint_pmf_sign_factor hp0.le (by linarith) Qi (hmarg i) (hmk1 i) (hmk2 i)]
        have hsum_u2 : ∀ x₁ : Bool, ∑ u₂ : Fin (kU₂ i), (margU₁ Qi).pmf u₁ * (margU₂ Qi).pmf u₂ *
            ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorA Qi u₁ * boolSign x₁) *
            (1 + btPosteriorB Qi u₂ * boolSign x₂) =
            (margU₁ Qi).pmf u₁ * ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorA Qi u₁ * boolSign x₁) := by
          intro x₁
          have h1 : ∀ u₂, (margU₁ Qi).pmf u₁ * (margU₂ Qi).pmf u₂ *
              ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorA Qi u₁ * boolSign x₁) *
              (1 + btPosteriorB Qi u₂ * boolSign x₂) =
              ((margU₁ Qi).pmf u₁ * ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) * (1 + btPosteriorA Qi u₁ * boolSign x₁)) *
              ((margU₂ Qi).pmf u₂ + boolSign x₂ * ((margU₂ Qi).pmf u₂ * btPosteriorB Qi u₂)) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, (margU₂ Qi).sum_one,
            btPosteriorB_mean_zero hp0.le (by linarith) Qi (hmarg i), mul_zero, add_zero, mul_one]
        simp_rw [hsum_u2]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have hpmf1 := pmf_X1_U1_eq Qi x₁ u₁
        change _ = (Qi.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) * (if x₁ = x₂ then 1 - p else p)
        rw [hpmf1]; cases x₁ <;> cases x₂ <;> dsimp only [boolSign, ρ, rho] <;> (try simp) <;> ring
      have hmgl := mrs_gerber_scalar (Qi.map (fun t => (t.1, t.2.2.1))) hp0.le hp1.le
      rw [← hpass] at hmgl
      have hH1 : shannonEntropy (Qi.map (fun t => (t.1, t.2.2.1))).fst = 1 := by
        have : (Qi.map (fun t => (t.1, t.2.2.1))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
          rw [← map_fst_eq_fst, map_comp_eq]
          have : Qi.map (fun t => t.1) = (dsbsDist p hp0.le (by linarith)).fst := by rw [← map_fst_eq_fst, ← hmarg i, map_comp_eq]; rfl
          change Qi.map (fun t => t.1) = _
          rw [this]; exact probDist_ext fun b => by cases b <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
        rw [this, shannonEntropy_bernoulli, binaryEntropy_half]
      have hH2 : shannonEntropy (Qi.map (fun t => (t.2.1, t.2.2.1))).fst = 1 := by
        have : (Qi.map (fun t => (t.2.1, t.2.2.1))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
          rw [← map_fst_eq_fst, map_comp_eq]
          have : Qi.map (fun t => t.2.1) = (dsbsDist p hp0.le (by linarith)).snd := by rw [← map_snd_eq_snd, ← hmarg i, map_comp_eq]; rfl
          change Qi.map (fun t => t.2.1) = _
          rw [this]; exact probDist_ext fun b => by cases b <;> simp [ProbDist.snd, dsbsDist, ProbDist.bernoulli] <;> ring
        rw [this, shannonEntropy_bernoulli, binaryEntropy_half]
      set r := mutualInfo (Qi.map (fun t => (t.1, t.2.2.1)))
      have hr_ce : condEntropy (Qi.map (fun t => (t.1, t.2.2.1))) = 1 - r := by
        dsimp only [r]; unfold mutualInfo condEntropy; rw [hH1]; ring
      rw [hr_ce] at hmgl
      have hmi2 : mutualInfo (Qi.map (fun t => (t.2.1, t.2.2.1))) = 1 - condEntropy (Qi.map (fun t => (t.2.1, t.2.2.1))) := by
        unfold mutualInfo condEntropy; rw [hH2]; ring
      have hr0 : 0 ≤ r := mutualInfo_nonneg _
      have hr1 : r ≤ 1 := by have := mutualInfo_le_entropy_fst (Qi.map (fun t => (t.1, t.2.2.1))); linarith
      have hsdpi := mglGain_le_sq_rho_mul hp0.le hp1.le hr0 hr1
      unfold mglGain at hsdpi; rw [binaryConv_comm] at hsdpi
      linarith
    have hIall := bt_mutualInfo_X1X2_U1U2 hp0.le (by linarith) Qi (hmarg i) (hmk1 i) (hmk2 i)
    rw [← bt_mutualInfo_X1_U1 hp0.le (by linarith) Qi (hmarg i),
        ← bt_mutualInfo_X2_U2 hp0.le (by linarith) Qi (hmarg i),
        ← bt_mutualInfo_U1_U2 hp0.le (by linarith) Qi (hmarg i) (hmk1 i) (hmk2 i)] at hIall
    have hIu_nn : 0 ≤ mutualInfo (Qi.map (fun t => (t.2.2.1, t.2.2.2))) := mutualInfo_nonneg _
    rw [hI1_eq, hI2_eq]
    nlinarith [hsum i, show 1 + ρ ^ 2 ≤ 2 by nlinarith]
  have havg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hcomp i) (hw0 i)
  have hlhs : 2 * (1 - binaryEntropy D) ≤ ∑ i : Fin m, w i *
      ((1 - condEntropy ((Q i).map (fun t => (t.1, (t.2.2.1, t.2.2.2))))) +
       (1 - condEntropy ((Q i).map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))))) := by
    simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw1]
    linarith
  have hrhs : ∑ i : Fin m, w i * ((1 + ρ ^ 2) * (r₁ i + r₂ i)) ≤ (1 + ρ ^ 2) * (R₁ + R₂) := by
    have : ∑ i : Fin m, w i * ((1 + ρ ^ 2) * (r₁ i + r₂ i)) =
        (1 + ρ ^ 2) * ((∑ i : Fin m, w i * r₁ i) + (∑ i : Fin m, w i * r₂ i)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + ρ ^ 2)]
  linarith

set_option maxHeartbeats 600000 in
private lemma cw_fano_ub {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
  let δ := Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + rho p ^ 2))
  minSumRateCWFano p hp0.le (by linarith) (1 / 2 - ε) (1 / 2 - ε) ≤ phiBits (2 * δ) := by
  set ρ := rho p
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := by unfold ρ rho; linarith
  have hρ1 : ρ < 1 := by unfold ρ rho; linarith
  intro δ
  have hphi_nn : 0 ≤ phiBits (2 * ε) := by
    unfold phiBits; linarith [binaryEntropy_le_one (by linarith : 0 ≤ (1 + 2 * ε) / 2) (by linarith : (1 + 2 * ε) / 2 ≤ 1)]
  have hphi_le : phiBits (2 * ε) ≤ 1 := by
    unfold phiBits; linarith [binaryEntropy_nonneg (by linarith : 0 ≤ (1 + 2 * ε) / 2) (by linarith : (1 + 2 * ε) / 2 ≤ 1)]
  -- Check `2 * δ ≤ 1` (since `phiBits (2 ε) * ln 2 ≤ (2 ε)² / 2 + (2 ε)⁴ / (1 - (2 ε)²) ≤ 1/4` for `ε < 1/4`!)
  -- Actually `phiBits (2 ε) ≤ phiBits (1/2) = 1 - h(3/4)`: even simpler, `phiNats (2 ε) ≤ 1/4` for `2 ε < 1/2`!
  have h2δ_le : 2 * δ ≤ 1 := by
    have hphi_sq : phiBits (2 * ε) * Real.log 2 ≤ (2 * ε) ^ 2 := by
      have h1' := one_add_mul_log_le_add_sq (show -1 < 2 * ε by linarith)
      have h2' := one_add_mul_log_le_add_sq (show -1 < -(2 * ε) by linarith)
      have hpn := phiNats_eq_half_sum (show -1 < 2 * ε by linarith) (show 2 * ε < 1 by linarith)
      unfold phiNats at hpn
      have : 1 + -(2 * ε) = 1 - 2 * ε := by ring
      rw [this] at h2'
      linarith
    have hδ2 : δ ^ 2 ≤ 1 / 4 := by
      dsimp only [δ]; rw [Real.sq_sqrt (by positivity)]
      calc phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2)
          ≤ (2 * ε) ^ 2 / 1 := div_le_div₀ (by positivity) hphi_sq zero_lt_one (by nlinarith)
        _ ≤ 1 / 4 := by nlinarith
    have hsq : (2 * δ) ^ 2 ≤ 1 ^ 2 := by linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * δ), Real.sqrt_sq zero_le_one] at this
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  -- Build Mode A (`Q1`) and Mode B (`Q2`) at distortion `q = 1/2 - δ`:
  set q := 1 / 2 - δ
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 / 2 := by dsimp only [q]; linarith
  obtain ⟨_, _, kU₁, kU₂, Q1, _, _, hmarg1, hmk1_1, hmk2_1, _, _, hR1_1, hR2_1, hR12_1⟩ :=
    one_encoder_modeA_in_bt hp0.le (by linarith) hq0 hq1
  -- Actually, we can build `Q1` directly via `btFromPosteriorMeans` with `P₁ = Unif(Fin 2), a = ±2δ, P₂ = Unif(Fin 1), b = 0`!
  let P₁ : ProbDist (Fin 2) := ProbDist.uniform
  let P₂ : ProbDist (Fin 1) := ProbDist.uniform
  let a : Fin 2 → ℝ := fun i => if i = 0 then 2 * δ else -(2 * δ)
  let b : Fin 1 → ℝ := fun _ => 0
  have ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1 := fun i => by fin_cases i <;> simp [a] <;> constructor <;> linarith
  have hb : ∀ j, -1 ≤ b j ∧ b j ≤ 1 := fun _ => by norm_num [b]
  have ha0 : ∑ i : Fin 2, P₁.pmf i * a i = 0 := by simp [P₁, ProbDist.uniform, Fin.sum_univ_two, a]
  have hb0 : ∑ j : Fin 1, P₂.pmf j * b j = 0 := by simp [b]
  let QA := btFromPosteriorMeans hp0.le (by linarith) P₁ P₂ a b ha hb ha0 hb0
  obtain ⟨hmA, hmk1A, hmk2A, hU1A, hU2A, haQA, hbQA⟩ :=
    posterior_mean_converse hp0.le (by linarith) P₁ P₂ a b ha hb ha0 hb0
  let QB : ProbDist (Bool × Bool × Fin 1 × Fin 2) := QA.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
  -- Compute `H(X₁ | U₁, U₂)` and `H(X₂ | U₁, U₂)` for `QA`:
  -- `H(X₁ | U₁, U₂) = 1 - φ(2 δ)` and `H(X₂ | U₁, U₂) = 1 - φ(2 ρ δ)`!
  have hH1A : condEntropy (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) = 1 - phiBits (2 * δ) := by
    have h1 : condEntropy (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) =
        1 - mutualInfo (QA.map (fun t => (t.1, t.2.2.1))) := by
      -- Since `U₂ : Fin 1` is constant, `H(X₁ | U₁, U₂) = H(X₁ | U₁) = 1 - I(X₁; U₁)`
      have hinj1 : Function.Injective (fun u : Fin 2 => (u, (0 : Fin 1))) := fun x y h => (Prod.mk.inj h).1
      have hinj2 : Function.Injective (fun p : Bool × Fin 2 => (p.1, (p.2, (0 : Fin 1)))) := fun x y h =>
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      have heq1 : QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2))) =
          (QA.map (fun t => (t.1, t.2.2.1))).map (fun p => (p.1, (p.2, (0 : Fin 1)))) := by
        rw [map_comp_eq]; congr 1; funext ⟨x₁, x₂, u₁, u₂⟩; simp [Subsingleton.elim u₂ 0]
      have heq2 : (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).snd =
          (QA.map (fun t => (t.1, t.2.2.1))).snd.map (fun u => (u, (0 : Fin 1))) := by
        rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd, map_comp_eq, map_comp_eq]
        congr 1; funext ⟨x₁, x₂, u₁, u₂⟩; simp [Subsingleton.elim u₂ 0]
      have hH_X1 : shannonEntropy (QA.map (fun t => (t.1, t.2.2.1))).fst = 1 := by
        have : (QA.map (fun t => (t.1, t.2.2.1))).fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
          rw [← map_fst_eq_fst, map_comp_eq]
          have : QA.map (fun t => t.1) = (dsbsDist p hp0.le (by linarith)).fst := by rw [← map_fst_eq_fst, ← hmA, map_comp_eq]; rfl
          change QA.map (fun t => t.1) = _
          rw [this]; exact probDist_ext fun x => by cases x <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
        rw [this, shannonEntropy_bernoulli, binaryEntropy_half]
      unfold condEntropy mutualInfo
      rw [heq2, heq1, shannonEntropy_map_of_injective _ hinj2 _, shannonEntropy_map_of_injective _ hinj1 _, hH_X1]; ring
    rw [h1, bt_mutualInfo_X1_U1 hp0.le (by linarith) QA hmA, hU1A]
    have hpos : ∀ i : Fin 2, 0 < P₁.pmf i := fun _ => by simp [P₁, ProbDist.uniform]
    have ha0_val : a 0 = 2 * δ := rfl
    have ha1_val : a 1 = -(2 * δ) := rfl
    have hq0 : btPosteriorA QA 0 = 2 * δ := haQA 0 (hpos 0)
    have hq1 : btPosteriorA QA 1 = -(2 * δ) := haQA 1 (hpos 1)
    simp only [Fin.sum_univ_two, hq0, hq1, P₁, ProbDist.uniform, Fintype.card_fin, Nat.cast_ofNat]
    have hsym : phiBits (-(2 * δ)) = phiBits (2 * δ) := by
      unfold phiBits; rw [show (1 + -(2 * δ)) / 2 = 1 - (1 + 2 * δ) / 2 by ring, ← binaryEntropy_symm]
    rw [hsym]; ring
  have hH2A : condEntropy (QA.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) = 1 - phiBits (2 * ρ * δ) := by
    -- Since `U₂ : Fin 1` is constant, `H(X₂ | U₁, U₂) = H(X₂ | U₁) = 1 - E[φ(ρ A)] = 1 - φ(2 ρ δ)`!
    have h1 : condEntropy (QA.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) =
        condEntropy (QA.map (fun t => (t.2.1, t.2.2.1))) := by
      have hinj1 : Function.Injective (fun u : Fin 2 => (u, (0 : Fin 1))) := fun x y h => (Prod.mk.inj h).1
      have hinj2 : Function.Injective (fun p : Bool × Fin 2 => (p.1, (p.2, (0 : Fin 1)))) := fun x y h =>
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1
      have heq1 : QA.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))) =
          (QA.map (fun t => (t.2.1, t.2.2.1))).map (fun p => (p.1, (p.2, (0 : Fin 1)))) := by
        rw [map_comp_eq]; congr 1; funext ⟨x₁, x₂, u₁, u₂⟩; simp [Subsingleton.elim u₂ 0]
      have heq2 : (QA.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).snd =
          (QA.map (fun t => (t.2.1, t.2.2.1))).snd.map (fun u => (u, (0 : Fin 1))) := by
        rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd, map_comp_eq, map_comp_eq]
        congr 1; funext ⟨x₁, x₂, u₁, u₂⟩; simp [Subsingleton.elim u₂ 0]
      unfold condEntropy
      rw [heq2, heq1, shannonEntropy_map_of_injective _ hinj2 _, shannonEntropy_map_of_injective _ hinj1 _]
    rw [h1, condEntropy_eq_expected_binaryEntropy]
    set PX := QA.map (fun t => (t.2.1, t.2.2.1))
    have hpmf : ∀ (x₂ : Bool) (u₁ : Fin 2), PX.pmf (x₂, u₁) =
        (1 / 2) * ((1 + ρ * a u₁ * boolSign x₂) / 2) := by
      intro x₂ u₁; classical dsimp only [PX, QA, btFromPosteriorMeans]; unfold ProbDist.map; dsimp only
      cases x₂ <;> fin_cases u₁ <;>
        simp [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, P₁, P₂, ProbDist.uniform,
          dsbsDist, a, b, boolSign, ρ, rho] <;> ring
    have hsnd : ∀ u₁ : Fin 2, PX.snd.pmf u₁ = 1 / 2 := fun u₁ => by
      unfold ProbDist.snd; simp [Fintype.sum_bool, hpmf, boolSign]; ring
    have hρδ_nn : 0 ≤ ρ * δ := mul_nonneg hρ0.le hδ0
    have hc0 : condMapErr PX 0 = (1 - 2 * ρ * δ) / 2 := by
      unfold condMapErr; rw [hsnd 0, ite_eq_right_iff.mpr (by norm_num), hpmf, hpmf]
      have ha0_val : a 0 = 2 * δ := rfl
      simp only [ha0_val, boolSign, Bool.false_eq_true, ↓reduceIte]
      rw [min_eq_right (by nlinarith [hρδ_nn])]; ring
    have hc1 : condMapErr PX 1 = (1 - 2 * ρ * δ) / 2 := by
      unfold condMapErr; rw [hsnd 1, ite_eq_right_iff.mpr (by norm_num), hpmf, hpmf]
      have ha1_val : a 1 = -(2 * δ) := rfl
      simp only [ha1_val, boolSign, Bool.false_eq_true, ↓reduceIte]
      rw [min_eq_left (by nlinarith [hρδ_nn])]; ring
    simp only [Fin.sum_univ_two, hsnd, hc0, hc1]
    unfold phiBits
    rw [show (1 + 2 * ρ * δ) / 2 = 1 - (1 - 2 * ρ * δ) / 2 by ring, ← binaryEntropy_symm]
    ring
  -- Check `(phiBits (2 δ) + phiBits (2 ρ δ)) / 2 ≥ phiBits (2 ε)`:
  have havg_H : (1 / 2) * (1 - phiBits (2 * δ)) + (1 / 2) * (1 - phiBits (2 * ρ * δ)) ≤
      binaryEntropy (1 / 2 - ε) := by
    have h1 := phiBits_ge_sq_div (show -1 ≤ 2 * δ by linarith) h2δ_le
    have h2 := phiBits_ge_sq_div (show -1 ≤ 2 * ρ * δ by nlinarith) (show 2 * ρ * δ ≤ 1 by nlinarith)
    have hδ2 : δ ^ 2 = phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2) := Real.sq_sqrt (by positivity)
    have hsum_ge : phiBits (2 * ε) ≤ (phiBits (2 * δ) + phiBits (2 * ρ * δ)) / 2 := by
      have h3 : ((2 * δ) ^ 2 + (2 * ρ * δ) ^ 2) / (4 * Real.log 2) = phiBits (2 * ε) := by
        rw [show (2 * δ) ^ 2 + (2 * ρ * δ) ^ 2 = 4 * (1 + ρ ^ 2) * δ ^ 2 by ring, hδ2]
        field_simp [hlog2.ne', (show 1 + ρ ^ 2 ≠ 0 by positivity)]
      have h4 : ((2 * δ) ^ 2 / (2 * Real.log 2) + (2 * ρ * δ) ^ 2 / (2 * Real.log 2)) / 2 =
          ((2 * δ) ^ 2 + (2 * ρ * δ) ^ 2) / (4 * Real.log 2) := by ring
      linarith
    have hphi_eps : phiBits (2 * ε) = 1 - binaryEntropy (1 / 2 - ε) := by
      unfold phiBits; rw [show (1 + 2 * ε) / 2 = 1 - (1 / 2 - ε) by ring, ← binaryEntropy_symm]
    linarith
  -- Now assemble `InCWFanoRegion` with `m = 2`, `w = (1/2, 1/2)`, `Q = (QA, QB)`, rates `(φ(2δ)/2, φ(2δ)/2)`!
  have hIallA : mutualInfo (QA.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) = phiBits (2 * δ) := by
    rw [bt_mutualInfo_X1X2_U1U2 hp0.le (by linarith) QA hmA hmk1A hmk2A, hU1A, hU2A]
    have hpos : ∀ i : Fin 2, 0 < P₁.pmf i := fun _ => by simp [P₁, ProbDist.uniform]
    have hpos2 : 0 < P₂.pmf 0 := by simp [P₂, ProbDist.uniform]
    have hpsi0 : psiBits 0 = 0 := by simp [psiBits, log2]
    have hq0 : btPosteriorA QA 0 = 2 * δ := haQA 0 (hpos 0)
    have hq1 : btPosteriorA QA 1 = -(2 * δ) := haQA 1 (hpos 1)
    have hqb0 : btPosteriorB QA 0 = 0 := hbQA 0 hpos2
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, hq0, hq1, hqb0, P₁, P₂, ProbDist.uniform,
      Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, mul_zero, hpsi0]
    have hsym : phiBits (-(2 * δ)) = phiBits (2 * δ) := by
      unfold phiBits; rw [show (1 + -(2 * δ)) / 2 = 1 - (1 + 2 * δ) / 2 by ring, ← binaryEntropy_symm]
    have hphi0 : phiBits 0 = 0 := by unfold phiBits; norm_num [binaryEntropy_half]
    rw [hsym, hphi0]; ring
  have hR1A : condMutualInfo (QA.map (fun t => (t.1, t.2.2.1, t.2.2.2))) = phiBits (2 * δ) := by
    have h1 : condMutualInfo (QA.map (fun t => (t.1, t.2.2.1, t.2.2.2))) =
        shannonEntropy (QA.map (fun t => (t.1, t.2.2.2))) - shannonEntropy (QA.map (fun t => t.2.2.2)) -
        condEntropy (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
      unfold condMutualInfo condEntropy
      simp only [← map_snd_eq_snd, map_comp_eq]
      have heq : shannonEntropy (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) =
          shannonEntropy (QA.map (fun t => (t.1, t.2.2.1, t.2.2.2))) := by
        let e : (Bool × Fin 2 × Fin 1) ≃ (Bool × (Fin 2 × Fin 1)) := Equiv.refl _
        have : QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2))) = (QA.map (fun t => (t.1, t.2.2.1, t.2.2.2))).map e := by
          rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv e]
      change shannonEntropy (QA.map (fun t => (t.1, t.2.2.2))) + shannonEntropy (QA.map (fun t => (t.2.2.1, t.2.2.2))) -
          shannonEntropy (QA.map (fun t => (t.1, t.2.2.1, t.2.2.2))) - shannonEntropy (QA.map (fun t => t.2.2.2)) =
        shannonEntropy (QA.map (fun t => (t.1, t.2.2.2))) - shannonEntropy (QA.map (fun t => t.2.2.2)) -
        (shannonEntropy (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) - shannonEntropy (QA.map (fun t => (t.2.2.1, t.2.2.2))))
      rw [heq]; ring
    have h2 : shannonEntropy (QA.map (fun t => (t.1, t.2.2.2))) = 1 := by
      have hinj : Function.Injective (fun x : Bool => (x, (0 : Fin 1))) := fun x y h => (Prod.mk.inj h).1
      have heq : QA.map (fun t => (t.1, t.2.2.2)) = (QA.map (fun t => t.1)).map (fun x => (x, (0 : Fin 1))) := by
        rw [map_comp_eq]; congr 1; funext ⟨x₁, x₂, u₁, u₂⟩; simp [Subsingleton.elim u₂ 0]
      have hX1 : QA.map (fun t => t.1) = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
        have : QA.map (fun t => t.1) = (dsbsDist p hp0.le (by linarith)).fst := by rw [← map_fst_eq_fst, ← hmA, map_comp_eq]; rfl
        rw [this]; exact probDist_ext fun x => by cases x <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
      rw [heq, shannonEntropy_map_of_injective _ hinj _, hX1, shannonEntropy_bernoulli, binaryEntropy_half]
    have h3 : shannonEntropy (QA.map (fun t => t.2.2.2)) = 0 := by
      have hle := shannonEntropy_le_log2_card (QA.map (fun t => t.2.2.2))
      have hnn := shannonEntropy_nonneg (QA.map (fun t => t.2.2.2))
      simp only [Fintype.card_fin, Nat.cast_one, log2, Real.log_one, zero_div] at hle
      linarith
    linarith
  have hR2A : condMutualInfo (QA.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) = 0 := by
    -- `U₂ : Fin 1` is constant!
    have : QA.map (fun t => (t.2.1, t.2.2.2, t.2.2.1)) = QA.map (fun t => (t.2.1, (0 : Fin 1), t.2.2.1)) := by
      congr 1; funext ⟨x₁, x₂, u₁, u₂⟩; simp [Subsingleton.elim u₂ 0]
    rw [this]
    exact InfoTheory.Known.Certificates.MultiterminalSourceCoding.condMutualInfo_map_const_snd QA (0 : Fin 1) _ _
  have hmB : QB.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
    dsimp only [QB]; rw [map_comp_eq]
    have : QA.map (fun t => (t.2.1, t.1)) = (dsbsDist p hp0.le (by linarith)).map Prod.swap := by rw [← hmA, map_comp_eq]; rfl
    change QA.map (fun t => (t.2.1, t.1)) = _
    rw [this]
    refine probDist_ext fun ⟨x₁, x₂⟩ => by cases x₁ <;> cases x₂ <;> simp [ProbDist.map, dsbsDist, Fintype.sum_prod_type, Fintype.sum_bool]
  have hphiδ_nn : 0 ≤ phiBits (2 * δ) := by
    unfold phiBits; linarith [binaryEntropy_le_one (by linarith : 0 ≤ (1 + 2 * δ) / 2) (by linarith : (1 + 2 * δ) / 2 ≤ 1)]
  -- Symmetry of `condEntropy` and `mutualInfo` for `QB`:
  have hH1B : condEntropy (QB.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) = 1 - phiBits (2 * ρ * δ) := by
    dsimp only [QB]; rw [map_comp_eq]
    let e : (Bool × (Fin 2 × Fin 1)) ≃ (Bool × (Fin 1 × Fin 2)) := Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm _ _)
    have heq : QA.map (fun t => (t.2.1, (t.2.2.2, t.2.2.1))) = (QA.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map e := by
      rw [map_comp_eq]; rfl
    change condEntropy (QA.map (fun t => (t.2.1, (t.2.2.2, t.2.2.1)))) = _
    rw [heq]
    unfold condEntropy; rw [shannonEntropy_map_equiv e]
    have hs : ((QA.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).map e).snd =
        (QA.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))).snd.map (Equiv.prodComm _ _) := by
      simp only [← map_snd_eq_snd, map_comp_eq]; rfl
    rw [hs, shannonEntropy_map_equiv (Equiv.prodComm _ _)]; exact hH2A
  have hH2B : condEntropy (QB.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) = 1 - phiBits (2 * δ) := by
    dsimp only [QB]; rw [map_comp_eq]
    let e : (Bool × (Fin 2 × Fin 1)) ≃ (Bool × (Fin 1 × Fin 2)) := Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm _ _)
    have heq : QA.map (fun t => (t.1, (t.2.2.2, t.2.2.1))) = (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).map e := by
      rw [map_comp_eq]; rfl
    change condEntropy (QA.map (fun t => (t.1, (t.2.2.2, t.2.2.1)))) = _
    rw [heq]
    unfold condEntropy; rw [shannonEntropy_map_equiv e]
    have hs : ((QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).map e).snd =
        (QA.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).snd.map (Equiv.prodComm _ _) := by
      simp only [← map_snd_eq_snd, map_comp_eq]; rfl
    rw [hs, shannonEntropy_map_equiv (Equiv.prodComm _ _)]; exact hH1A
  have hIallB : mutualInfo (QB.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) = phiBits (2 * δ) := by
    dsimp only [QB]; rw [map_comp_eq]
    let e1 : (Bool × Bool) ≃ (Bool × Bool) := Equiv.prodComm _ _
    let e2 : (Fin 2 × Fin 1) ≃ (Fin 1 × Fin 2) := Equiv.prodComm _ _
    let e := Equiv.prodCongr e1 e2
    have heq : QA.map ((fun t : Bool × Bool × Fin 1 × Fin 2 => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) ∘
        fun t : Bool × Bool × Fin 2 × Fin 1 => (t.2.1, t.1, t.2.2.2, t.2.2.1)) =
        (QA.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
    rw [heq]; unfold mutualInfo; rw [shannonEntropy_map_equiv e]
    have hf : ((QA.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e).fst =
        (QA.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).fst.map e1 := by
      simp only [← map_fst_eq_fst, map_comp_eq]; rfl
    have hs : ((QA.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e).snd =
        (QA.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).snd.map e2 := by
      simp only [← map_snd_eq_snd, map_comp_eq]; rfl
    rw [hf, hs, shannonEntropy_map_equiv e1, shannonEntropy_map_equiv e2]; exact hIallA
  have hin : InCWFanoRegion (dsbsDist p hp0.le (by linarith)) (phiBits (2 * δ) / 2) (phiBits (2 * δ) / 2) (1 / 2 - ε) (1 / 2 - ε) := by
    refine ⟨by linarith, by linarith, 2, fun _ => 1 / 2,
      fun i => match i with | ⟨0, _⟩ => phiBits (2 * δ) | ⟨1, _⟩ => 0,
      fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => phiBits (2 * δ),
      fun i => match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1,
      fun i => match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2,
      fun i => match i with | ⟨0, _⟩ => QA | ⟨1, _⟩ => QB,
      fun _ => by norm_num, by simp,
      fun i => by fin_cases i; exact hmA; exact hmB,
      fun i => by fin_cases i; exact hmk1A; dsimp only [QB]; rw [map_comp_eq]; exact hmk2A,
      fun i => by fin_cases i; exact hmk2A; dsimp only [QB]; rw [map_comp_eq]; exact hmk1A,
      by rw [Fin.sum_univ_two]; dsimp only; rw [hH1A, hH1B]; exact havg_H,
      by rw [Fin.sum_univ_two]; dsimp only; rw [hH2A, hH2B]; linarith,
      fun i => by
        fin_cases i
        · exact hR1A.le
        · dsimp only [QB]; rw [map_comp_eq]; exact hR2A.le,
      fun i => by
        fin_cases i
        · exact hR2A.le
        · dsimp only [QB]; rw [map_comp_eq]; exact hR1A.le,
      fun i => by fin_cases i; simp [hIallA]; simp [hIallB],
      by rw [Fin.sum_univ_two]; dsimp only; linarith,
      by rw [Fin.sum_univ_two]; dsimp only; linarith⟩
  have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ, InCWFanoRegion (dsbsDist p hp0.le (by linarith)) R₁ R₂ (1 / 2 - ε) (1 / 2 - ε) ∧ s = R₁ + R₂ } :=
    ⟨0, by rintro s ⟨R₁, R₂, ⟨h1, h2, -⟩, rfl⟩; linarith⟩
  unfold minSumRateCWFano
  calc _ ≤ phiBits (2 * δ) / 2 + phiBits (2 * δ) / 2 := csInf_le hbdd ⟨_, _, hin, rfl⟩
  _ = phiBits (2 * δ) := by ring

/-- **Theorem 7(2a)** (`lowrate_cw_fano_limit`, Eq. (52)):
    `lim_{ε ↓ 0} R_sum^{CW-Fano}(1/2 - ε, 1/2 - ε) / ε² = 2 / (κ_out(ρ) ln 2)`. -/
theorem lowrate_cw_fano_limit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Tendsto (fun ε => minSumRateCWFano p hp0.le (by linarith) (1 / 2 - ε) (1 / 2 - ε) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 / (kappaOut (rho p) * Real.log 2))) := by
  set ρ := rho p
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := by unfold ρ rho; linarith
  have hρ1 : ρ < 1 := by unfold ρ rho; linarith
  have hcw_sdpi_lb : ∀ D : ℝ, 0 ≤ D → D ≤ 1 / 2 →
      (2 / (1 + ρ ^ 2)) * (1 - binaryEntropy D) ≤ minSumRateCWFano p hp0.le (by linarith) D D :=
    fun _ hD0 hD1 => cw_fano_sdpi_lb hp0 hp1 hD0 hD1
  have hcw_ub : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      let δ := Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2))
      minSumRateCWFano p hp0.le (by linarith) (1 / 2 - ε) (1 / 2 - ε) ≤ phiBits (2 * δ) :=
    fun _ hε0 hε1 => cw_fano_ub hp0 hp1 hε0 hε1
  have hphi_lim : Tendsto (fun x : ℝ => phiBits x / x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (1 / (2 * Real.log 2))) := by
    -- Extract directly from `lowrate_exact_limit` or prove cleanly via `phiBits_ge_sq_div` + `phiNats_ub`:
    -- Wait: `(1 + x) ln(1 + x) + (1 - x) ln(1 - x) ≤ x² + x⁴ / (1 - x²)` — let's use the 3-line bound
    -- `phiBits x ≤ (x² / 2 + x⁴ / (1 - x²)) / ln 2`? Actually `phiNats x - x² / 2 ≤ x³ / (1 - x)` is even shorter!
    -- Check: `d/dt (phiNats t - t²/2) = (ln(1+t) - ln(1-t))/2 - t`.
    -- By `ln(1+t) ≤ t` and `-ln(1-t) = ln(1 + t/(1-t)) ≤ t/(1-t)`,
    -- `(ln(1+t) - ln(1-t))/2 - t ≤ (t + t/(1-t))/2 - t = t² / (2(1-t))`!!
    -- OMG!! NO SECOND DERIVATIVE NEEDED AT ALL!!
    -- `d/dt (phiNats t - t²/2) ≤ t² / (2(1 - t)) ≤ x² / (2(1 - x))` on `[0, x]`,
    -- so by MVT on `[0, x]`, `phiNats x - x²/2 ≤ x * (x² / (2(1 - x))) = x³ / (2(1 - x))`!!
    have hphi_ub : ∀ x : ℝ, 0 < x → x < 1 → phiBits x ≤ (x ^ 2 / 2 + x ^ 3 / (2 * (1 - x))) / Real.log 2 := by
      intro x hx0 hx1
      suffices h : phiNats x ≤ x ^ 2 / 2 + x ^ 3 / (2 * (1 - x)) by
        unfold phiNats at h; rw [le_div_iff₀ hlog2]; linarith
      let f : ℝ → ℝ := fun u => ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2 - u ^ 2 / 2
      have hf_deriv : ∀ u ∈ Icc (0 : ℝ) x, HasDerivAt f ((Real.log (1 + u) - Real.log (1 - u)) / 2 - u) u := by
        intro u hu
        have h1 : 0 < 1 + u := by linarith [hu.1]
        have h2 : 0 < 1 - u := by linarith [hu.2]
        have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 u := (hasDerivAt_id u).const_add 1
        have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) u := (hasDerivAt_id u).const_sub 1
        have hd1 : HasDerivAt (fun y => (1 + y) * Real.log (1 + y)) (Real.log (1 + u) + 1) u := by
          convert ha.mul (ha.log h1.ne') using 1; field_simp [h1.ne']
        have hd2 : HasDerivAt (fun y => (1 - y) * Real.log (1 - y)) (-Real.log (1 - u) - 1) u := by
          convert hb.mul (hb.log h2.ne') using 1; field_simp [h2.ne']; ring
        have hd3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) u u := by convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1; ring
        convert ((hd1.add hd2).div_const (2 : ℝ)).sub hd3 using 1; ring
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hx0
        (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu => hf_deriv u ⟨hu.1.le, hu.2.le⟩)
      have hc1 : 0 < 1 + c := by linarith [hc.1]
      have hc2 : 0 < 1 - c := by linarith [hc.2]
      have hln1 : Real.log (1 + c) ≤ c := by linarith [Real.log_le_sub_one_of_pos hc1]
      have hln2 : -Real.log (1 - c) ≤ c / (1 - c) := by
        have h := Real.log_le_sub_one_of_pos (div_pos one_pos hc2)
        rw [Real.log_div one_ne_zero hc2.ne', Real.log_one, zero_sub] at h
        have heq : 1 / (1 - c) - 1 = c / (1 - c) := by field_simp [hc2.ne']; ring
        linarith
      have hderiv_le : (Real.log (1 + c) - Real.log (1 - c)) / 2 - c ≤ x ^ 2 / (2 * (1 - x)) := by
        have h1 : (Real.log (1 + c) - Real.log (1 - c)) / 2 - c ≤ c ^ 2 / (2 * (1 - c)) := by
          have : (c + c / (1 - c)) / 2 - c = c ^ 2 / (2 * (1 - c)) := by field_simp [hc2.ne']; ring
          linarith
        have h2 : c ^ 2 / (2 * (1 - c)) ≤ x ^ 2 / (2 * (1 - x)) := by
          refine div_le_div₀ (sq_nonneg x) (pow_le_pow_left₀ hc.1.le hc.2.le 2) (by linarith) (by linarith [hc.2])
        linarith
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero, sub_zero, eq_div_iff hx0.ne'] at hslope
      rw [phiNats_eq_half_sum (by linarith) hx1]
      dsimp only [f] at hslope
      have := mul_le_mul_of_nonneg_right hderiv_le hx0.le
      linarith [show x ^ 2 / (2 * (1 - x)) * x = x ^ 3 / (2 * (1 - x)) by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun x : ℝ => (1 / 2 + x / (2 * (1 - x))) / Real.log 2) (nhdsWithin 0 (Ioi 0))
          (nhds (1 / (2 * Real.log 2))) by
        have h1 : Tendsto (fun x : ℝ => (1 / 2 + x / (2 * (1 - x))) / Real.log 2) (nhds 0)
            (nhds ((1 / 2 + (0 : ℝ) / (2 * (1 - 0))) / Real.log 2)) := by
          refine ContinuousAt.tendsto ?_; fun_prop (disch := norm_num)
        have hval : (1 / 2 + (0 : ℝ) / (2 * (1 - 0))) / Real.log 2 = 1 / (2 * Real.log 2) := by norm_num; ring
        rw [hval] at h1; exact h1.mono_left nhdsWithin_le_nhds)
      ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      rw [le_div_iff₀ (sq_pos_of_pos hx.1)]
      have := phiBits_ge_sq_div (by linarith [hx.1]) hx.2.le
      linarith [show 1 / (2 * Real.log 2) * x ^ 2 = x ^ 2 / (2 * Real.log 2) by ring]
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      rw [div_le_iff₀ (sq_pos_of_pos hx.1)]
      have := hphi_ub x hx.1 hx.2
      linarith [show (1 / 2 + x / (2 * (1 - x))) / Real.log 2 * x ^ 2 = (x ^ 2 / 2 + x ^ 3 / (2 * (1 - x))) / Real.log 2 by ring]
  -- Now squeeze `minSumRateCWFano(1/2 - ε, 1/2 - ε) / ε²`:
  have hlb_lim : Tendsto (fun ε : ℝ => ((2 / (1 + ρ ^ 2)) * (1 - binaryEntropy (1 / 2 - ε))) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 / (kappaOut ρ * Real.log 2))) := by
    have hcomp : Tendsto (fun ε : ℝ => phiBits (2 * ε) / (2 * ε) ^ 2) (nhdsWithin 0 (Ioi 0))
        (nhds (1 / (2 * Real.log 2))) :=
      hphi_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε hε => by show 0 < 2 * ε; linarith [Set.mem_Ioi.mp hε]))
    have hmul := hcomp.const_mul (8 / (1 + ρ ^ 2))
    have heq : (fun ε : ℝ => (8 / (1 + ρ ^ 2)) * (phiBits (2 * ε) / (2 * ε) ^ 2)) =
        fun ε => ((2 / (1 + ρ ^ 2)) * (1 - binaryEntropy (1 / 2 - ε))) / ε ^ 2 := by
      funext ε
      have : phiBits (2 * ε) = 1 - binaryEntropy (1 / 2 - ε) := by
        unfold phiBits; rw [show (1 + 2 * ε) / 2 = 1 - (1 / 2 - ε) by ring, ← binaryEntropy_symm]
      rw [this]; ring
    rw [heq] at hmul
    have hval : 8 / (1 + ρ ^ 2) * (1 / (2 * Real.log 2)) = 2 / (kappaOut ρ * Real.log 2) := by
      unfold kappaOut; field_simp [(show 1 + ρ ^ 2 ≠ 0 by positivity), hlog2.ne']; ring
    rwa [hval] at hmul
  have hub_lim : Tendsto (fun ε : ℝ =>
      phiBits (2 * Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2))) / ε ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 / (kappaOut ρ * Real.log 2))) := by
    -- Write as `(phiBits (2 δ) / (2 δ)²) * ((2 δ)² / ε²)`, where `(2 δ)² / ε² = (4 ln 2 / (1 + ρ²)) * (phiBits (2 ε) / ε²)`!
    have hδ_to0 : Tendsto (fun ε : ℝ => 2 * Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hphi0' : Tendsto (fun ε : ℝ => phiBits (2 * ε)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          have h1 : Tendsto (fun ε : ℝ => (phiBits (2 * ε) / (2 * ε) ^ 2) * (2 * ε) ^ 2) (nhdsWithin 0 (Ioi 0))
              (nhds (1 / (2 * Real.log 2) * 0)) := by
            have hcomp : Tendsto (fun ε : ℝ => phiBits (2 * ε) / (2 * ε) ^ 2) (nhdsWithin 0 (Ioi 0))
                (nhds (1 / (2 * Real.log 2))) :=
              hphi_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa using (continuous_const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds)
                (eventually_nhdsWithin_of_forall fun ε hε => by show 0 < 2 * ε; linarith [Set.mem_Ioi.mp hε]))
            have hsq : Tendsto (fun ε : ℝ => (2 * ε) ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
              simpa using ((continuous_const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds).pow 2
            exact hcomp.mul hsq
          rw [mul_zero] at h1
          exact h1.congr' (eventually_nhdsWithin_of_forall fun ε hε => by
            have hne : (2 * ε) ^ 2 ≠ 0 := by positivity [Set.mem_Ioi.mp hε]
            exact div_mul_cancel₀ _ hne)
        have h2 := ((hphi0'.mul_const (Real.log 2)).div_const (1 + ρ ^ 2)).sqrt.const_mul 2
        simpa using h2
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
        show 0 < 2 * Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2))
        have hpos : 0 < phiBits (2 * ε) := by
          have := phiBits_ge_sq_div (x := 2 * ε) (by linarith [hε.1]) (by linarith [hε.2])
          have : 0 < (2 * ε) ^ 2 / (2 * Real.log 2) := by positivity [hε.1]
          linarith
        positivity
    have hA : Tendsto (fun ε : ℝ => phiBits (2 * Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2))) /
        (2 * Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2))) ^ 2)
        (nhdsWithin 0 (Ioi 0)) (nhds (1 / (2 * Real.log 2))) := hphi_lim.comp hδ_to0
    have hB : Tendsto (fun ε : ℝ => (4 * Real.log 2 / (1 + ρ ^ 2)) * (4 * (phiBits (2 * ε) / (2 * ε) ^ 2)))
        (nhdsWithin 0 (Ioi 0)) (nhds ((4 * Real.log 2 / (1 + ρ ^ 2)) * (4 * (1 / (2 * Real.log 2))))) := by
      have hcomp : Tendsto (fun ε : ℝ => phiBits (2 * ε) / (2 * ε) ^ 2) (nhdsWithin 0 (Ioi 0))
          (nhds (1 / (2 * Real.log 2))) :=
        hphi_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ε hε => by show 0 < 2 * ε; linarith [Set.mem_Ioi.mp hε]))
      exact (hcomp.const_mul 4).const_mul (4 * Real.log 2 / (1 + ρ ^ 2))
    have hprod := hA.mul hB
    have hval : 1 / (2 * Real.log 2) * (4 * Real.log 2 / (1 + ρ ^ 2) * (4 * (1 / (2 * Real.log 2)))) =
        2 / (kappaOut ρ * Real.log 2) := by
      unfold kappaOut; field_simp [hlog2.ne', (show 1 + ρ ^ 2 ≠ 0 by positivity)]; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    have hpos : 0 < phiBits (2 * ε) := by
      have := phiBits_ge_sq_div (x := 2 * ε) (by linarith [hε.1]) (by linarith [hε.2])
      have : 0 < (2 * ε) ^ 2 / (2 * Real.log 2) := by positivity [hε.1]
      linarith
    have hsq : (2 * Real.sqrt (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2))) ^ 2 =
        4 * (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    have hne1 : (4 : ℝ) * (phiBits (2 * ε) * Real.log 2 / (1 + ρ ^ 2)) ≠ 0 := by positivity
    have hne2 : (2 * ε) ^ 2 ≠ 0 := by positivity [hε.1]
    field_simp [hne1, hne2, (show 1 + ρ ^ 2 ≠ 0 by positivity), hlog2.ne', hε.1.ne']; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    exact div_le_div_of_nonneg_right (hcw_sdpi_lb (1 / 2 - ε) (by linarith [hε.2]) (by linarith [hε.1])) (sq_nonneg ε)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hε
    exact div_le_div_of_nonneg_right (hcw_ub ε hε.1 hε.2) (sq_nonneg ε)

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
