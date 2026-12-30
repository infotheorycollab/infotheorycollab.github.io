import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.OuterBlindnessFlagDef

/-!
# Flag-Masked Backward Channel Mutual Information Exact Formula & O(D²) Excess Bound

Proves:
1. `centralizedBackwardDist_mi`: `I(X₁, X₂; X̂₁, X̂₂) = SLB(D, D)`.
2. `flagMaskedDist_mi_exact`: `I(X₁, X₂; U₁, U₂) - SLB(D, D) = (1 - p')(h(2 a s0) - a h(2 s0)) + p'(h(a s1) - a h(s1))`.
3. `flagMaskedDist_mi_excess_bound`: The `O_p(D²)` + `O_p(D³)` upper bound via Lemma 2 (`h_scale_bound`).
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-- Mutual information of `centralizedBackwardDist p' D` equals `SLB(D, D)`. -/
lemma centralizedBackwardDist_mi {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hp'0 : 0 ≤ (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) ≤ 1) :
    mutualInfo (centralizedBackwardDist ((p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) D hp'0 hp'1 hD0.le (by linarith)) =
      slb p D D := by
  set p' := (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))
  let Pback := centralizedBackwardDist p' D hp'0 hp'1 hD0.le (by linarith)
  have hPback_fst := centralizedBackwardDist_fst hp0 hp1 hD0 hDlt hD1 hp'0 hp'1
  have hQsnd : Pback.snd = dsbsDist p' hp'0 hp'1 := by
    refine probDist_ext fun ⟨y₁, y₂⟩ => ?_
    unfold ProbDist.snd Pback centralizedBackwardDist; dsimp only
    rw [Fintype.sum_prod_type]
    cases y₁ <;> cases y₂ <;> simp <;> ring
  let e : ((Bool × Bool) × (Bool × Bool)) ≃ ((Bool × Bool) × (Bool × Bool)) :=
    ⟨fun t => (t.2, (xor t.1.1 t.2.1, xor t.1.2 t.2.2)),
     fun s => ((xor s.2.1 s.1.1, xor s.2.2 s.1.2), s.1),
     fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl,
     fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by cases a <;> cases b <;> cases c <;> cases d <;> rfl⟩
  let B := ProbDist.bernoulli D hD0.le (by linarith)
  have hQmap : Pback.map e = (dsbsDist p' hp'0 hp'1).prod (B.prod B) := by
    refine probDist_ext fun s => ?_
    classical
    have h1 : (Pback.map e).pmf s = Pback.pmf (e.symm s) := by
      unfold ProbDist.map; dsimp only; rw [Finset.sum_eq_single (e.symm s)]
      · simp
      · intro a _ hne; have : e a ≠ s := fun h => hne (e.symm_apply_eq.mpr h.symm).symm; simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]; rcases s with ⟨⟨y₁, y₂⟩, ⟨e₁, e₂⟩⟩
    cases y₁ <;> cases y₂ <;> cases e₁ <;> cases e₂ <;>
      simp [Pback, centralizedBackwardDist, e, ProbDist.prod, B, ProbDist.bernoulli] <;> ring
  have hH_prod : ∀ {α β : Type} [Fintype α] [Fintype β] (P₁ : ProbDist α) (P₂ : ProbDist β),
      shannonEntropy (P₁.prod P₂) = shannonEntropy P₁ + shannonEntropy P₂ := by
    intro α β _ _ P₁ P₂
    have hmi := mutualInfo_prod P₁ P₂
    have hf : (P₁.prod P₂).fst = P₁ := probDist_ext fun a => by
      simp [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, P₂.sum_one]
    have hs : (P₁.prod P₂).snd = P₂ := probDist_ext fun b => by
      simp [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P₁.sum_one]
    unfold mutualInfo at hmi; rw [hf, hs] at hmi; linarith
  have hHQ : shannonEntropy Pback = shannonEntropy (dsbsDist p' hp'0 hp'1) + 2 * binaryEntropy D := by
    rw [← shannonEntropy_map_equiv e Pback, hQmap, hH_prod, hH_prod,
        shannonEntropy_bernoulli D hD0.le (by linarith)]; ring
  unfold mutualInfo slb
  rw [hPback_fst, hQsnd, hHQ, shannonEntropy_dsbs p hp0.le (by linarith)]; ring

set_option maxHeartbeats 800000 in
/-- Exact mutual information excess of `flagMaskedDist` over `SLB(D, D)`. -/
lemma flagMaskedDist_mi_exact {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hDlt : D < 1 / 2) (hD1 : 2 * D * (1 - D) < p)
    (hΔ0 : let q := 2 * D * (1 - D)
           let p' := (p - q) / (1 - 2 * q)
           let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
           2 * Δ < (1 - p') * (1 - D) ^ 2 / (1 - p) ∧ Δ < p' * (1 - D) ^ 2 / p)
    (hp'0 : 0 < (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))))
    (hp'1 : (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D))) < 1)
    (hΔ_pos : 0 < D * (1 - p - binaryConv ((p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) D) / (p * (1 - p)))
    (hs0_le : 2 * ((D * (1 - p - binaryConv ((p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) D) / (p * (1 - p))) /
        ((1 - (p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) * (1 - D) ^ 2 / (1 - p))) ≤ 1 / 4)
    (hs1_le : (D * (1 - p - binaryConv ((p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) D) / (p * (1 - p))) /
        (((p - 2 * D * (1 - D)) / (1 - 2 * (2 * D * (1 - D)))) * (1 - D) ^ 2 / p) ≤ 1 / 4) :
    let q := 2 * D * (1 - D)
    let p' := (p - q) / (1 - 2 * q)
    let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
    let s0 := Δ / ((1 - p') * (1 - D) ^ 2 / (1 - p))
    let s1 := Δ / (p' * (1 - D) ^ 2 / p)
    let a := (1 - D) ^ 2
    mutualInfo ((flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0).map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) - slb p D D =
      (1 - p') * (binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0)) +
      p' * (binaryEntropy (a * s1) - a * binaryEntropy s1) := by
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set q00_0 := (1 - p') * (1 - D) ^ 2 / (1 - p)
  set q00_1 := p' * (1 - D) ^ 2 / p
  set s0 := Δ / q00_0
  set s1 := Δ / q00_1
  set a := (1 - D) ^ 2
  let Q := flagMaskedDist p D hp0 hp1 hD0 hDlt hD1 hΔ0
  let Pback := centralizedBackwardDist p' D hp'0.le hp'1.le hD0.le (by linarith)
  have hPback_fst := centralizedBackwardDist_fst hp0 hp1 hD0 hDlt hD1 hp'0.le hp'1.le
  have hQ_marg := flagMaskedDist_marg hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0.le hp'1.le
  have hQeQ : ∀ t, Q.pmf t = Pback.pmf (flagMaskedEquiv t).1 *
      flagMaskedPflag s0 s1 (xor (flagMaskedEquiv t).1.1.1 (flagMaskedEquiv t).1.2.1)
        (xor (flagMaskedEquiv t).1.1.2 (flagMaskedEquiv t).1.2.2)
        (xor (flagMaskedEquiv t).1.1.1 (flagMaskedEquiv t).1.1.2)
        (flagMaskedEquiv t).2.1 (flagMaskedEquiv t).2.2 :=
    flagMaskedDist_pmf_eq hp0 hp1 hD0 hDlt hD1 hΔ0 hp'0.le hp'1.le
  have hPback_mi : mutualInfo Pback = slb p D D :=
    centralizedBackwardDist_mi hp0 hp1 hD0 hDlt hD1 hp'0.le hp'1.le
  rw [← hPback_mi]
  let QXf := Q.map flagMaskedEquiv
  have hQXf_pmf : ∀ x xh f, QXf.pmf ((x, xh), f) =
      Pback.pmf (x, xh) * flagMaskedPflag s0 s1 (xor x.1 xh.1) (xor x.2 xh.2) (xor x.1 x.2) f.1 f.2 := by
    intro x xh f; classical
    dsimp only [QXf]; unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (flagMaskedEquiv.symm ((x, xh), f))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]; rw [hQeQ, Equiv.apply_symm_apply]
    · intro t _ ht
      have : flagMaskedEquiv t ≠ ((x, xh), f) := fun h => ht (flagMaskedEquiv.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdiff_H : mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) - mutualInfo Pback =
      (shannonEntropy (QXf.map (fun s => (s.1.2, s.2))) - shannonEntropy Pback.snd) -
      (shannonEntropy QXf - shannonEntropy Pback) := by
    have h1 : (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).fst = Pback.fst := by
      rw [← map_fst_eq_fst, map_comp_eq]
      change Q.map (fun t => (t.1, t.2.1)) = Pback.fst
      rw [hQ_marg, hPback_fst]
    have h2 : shannonEntropy (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) = shannonEntropy QXf := by
      let e1 : (Bool × Bool × Fin 4 × Fin 4) ≃ ((Bool × Bool) × (Fin 4 × Fin 4)) :=
        ⟨fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)), fun s => (s.1.1, s.1.2, s.2.1, s.2.2),
         fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
      change shannonEntropy (Q.map e1) = shannonEntropy (Q.map flagMaskedEquiv)
      rw [shannonEntropy_map_equiv e1 Q, shannonEntropy_map_equiv flagMaskedEquiv Q]
    have h3 : shannonEntropy ((Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).snd) =
        shannonEntropy (QXf.map (fun s => (s.1.2, s.2))) := by
      rw [← map_snd_eq_snd, map_comp_eq]
      change shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))) = _
      let e2 : (Fin 4 × Fin 4) ≃ ((Bool × Bool) × (Bool × Bool)) :=
        ⟨fun u => let (a₁, f₁) := fin4EquivBoolPair u.1; let (a₂, f₂) := fin4EquivBoolPair u.2
          ((xor a₁ (f₁ && f₂), xor a₂ (f₁ && f₂)), (f₁, f₂)),
         fun s => (fin4EquivBoolPair.symm (xor s.1.1 (s.2.1 && s.2.2), s.2.1),
                   fin4EquivBoolPair.symm (xor s.1.2 (s.2.1 && s.2.2), s.2.2)),
         fun ⟨u₁, u₂⟩ => by
           rcases hu1 : fin4EquivBoolPair u₁ with ⟨a₁, f₁⟩
           rcases hu2 : fin4EquivBoolPair u₂ with ⟨a₂, f₂⟩
           simp only [hu1, hu2]
           have hx1 : xor (xor a₁ (f₁ && f₂)) (f₁ && f₂) = a₁ := by cases a₁ <;> cases f₁ <;> cases f₂ <;> rfl
           have hx2 : xor (xor a₂ (f₁ && f₂)) (f₁ && f₂) = a₂ := by cases a₂ <;> cases f₁ <;> cases f₂ <;> rfl
           rw [hx1, hx2, ← hu1, ← hu2, Equiv.symm_apply_apply, Equiv.symm_apply_apply],
         fun ⟨⟨xh₁, xh₂⟩, ⟨f₁, f₂⟩⟩ => by
           simp only [Equiv.apply_symm_apply]
           have hx1 : xor (xor xh₁ (f₁ && f₂)) (f₁ && f₂) = xh₁ := by cases xh₁ <;> cases f₁ <;> cases f₂ <;> rfl
           have hx2 : xor (xor xh₂ (f₁ && f₂)) (f₁ && f₂) = xh₂ := by cases xh₂ <;> cases f₁ <;> cases f₂ <;> rfl
           rw [hx1, hx2]⟩
      have heq : QXf.map (fun s => (s.1.2, s.2)) = (Q.map (fun t => (t.2.2.1, t.2.2.2))).map e2 := by
        dsimp only [QXf]; rw [map_comp_eq, map_comp_eq]; rfl
      rw [heq, shannonEntropy_map_equiv e2]
    unfold mutualInfo
    rw [h1, h2, h3]; ring
  rw [hdiff_H]
  have hscale : ∀ c r : ℝ, 0 ≤ c → 0 ≤ r →
      negPLogP (c * r) = c * negPLogP r + r * negPLogP c := by
    intro c r hc hr
    rcases hc.eq_or_lt with rfl | hcpos; · simp [negPLogP]
    rcases hr.eq_or_lt with rfl | hrpos; · simp [negPLogP]
    have hcr := mul_pos hcpos hrpos
    simp only [negPLogP, not_le.mpr hcr, not_le.mpr hcpos, not_le.mpr hrpos, ↓reduceIte, log2]
    rw [Real.log_mul hcpos.ne' hrpos.ne']; ring
  have hq00_0_pos : 0 < q00_0 := div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith : 0 < 1 - D))) (by linarith)
  have hq00_1_pos : 0 < q00_1 := div_pos (mul_pos hp'0 (sq_pos_of_pos (by linarith : 0 < 1 - D))) hp0
  have hs0_pos : 0 < s0 := div_pos hΔ_pos hq00_0_pos
  have hs1_pos : 0 < s1 := div_pos hΔ_pos hq00_1_pos
  have ha0 : 0 < a := sq_pos_of_pos (by linarith : 0 < 1 - D)
  have ha_le : a ≤ 1 := by dsimp only [a]; nlinarith
  have hH2 : shannonEntropy QXf - shannonEntropy Pback =
      (1 - p') * a * (binaryEntropy (2 * s0) + 2 * s0) + p' * a * binaryEntropy s1 := by
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    have hterm : ∀ y : (Bool × Bool) × (Bool × Bool),
        (∑ f : Bool × Bool, negPLogP (QXf.pmf (y, f))) - negPLogP (Pback.pmf y) =
        Pback.pmf y * (∑ f : Bool × Bool, negPLogP (flagMaskedPflag s0 s1 (xor y.1.1 y.2.1) (xor y.1.2 y.2.2) (xor y.1.1 y.1.2) f.1 f.2)) := by
      intro y
      have h1 : ∀ f : Bool × Bool, negPLogP (QXf.pmf (y, f)) =
          Pback.pmf y * negPLogP (flagMaskedPflag s0 s1 (xor y.1.1 y.2.1) (xor y.1.2 y.2.2) (xor y.1.1 y.1.2) f.1 f.2) +
          flagMaskedPflag s0 s1 (xor y.1.1 y.2.1) (xor y.1.2 y.2.2) (xor y.1.1 y.1.2) f.1 f.2 * negPLogP (Pback.pmf y) := by
        intro f; rw [hQXf_pmf]
        exact hscale _ _ (Pback.nonneg y) (by dsimp only [flagMaskedPflag]; split_ifs <;> linarith)
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type, flagMaskedPflag_sum]
      ring
    simp_rw [hterm]
    have hflagH_0 : ∑ f : Bool × Bool, negPLogP (flagMaskedPflag s0 s1 false false false f.1 f.2) =
        binaryEntropy (2 * s0) + 2 * s0 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, flagMaskedPflag, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        and_self, and_false, false_and, negPLogP, le_refl, add_zero]
      have hhalf : negPLogP s0 = s0 + negPLogP (2 * s0) / 2 := by
        have h2s0_pos : 0 < 2 * s0 := by linarith
        simp only [negPLogP, not_le.mpr hs0_pos, not_le.mpr h2s0_pos, ↓reduceIte, log2]
        rw [Real.log_mul two_ne_zero hs0_pos.ne']
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hlog2]; ring
      have h1 : negPLogP s0 + negPLogP s0 + negPLogP (1 - 2 * s0) = binaryEntropy (2 * s0) + 2 * s0 := by
        rw [hhalf]; unfold binaryEntropy; ring
      have h12s0 : 0 < 1 - 2 * s0 := by linarith [hs0_le]
      have h1' : -(s0 * log2 s0) + -(s0 * log2 s0) + (2 * s0 - 1) * log2 (1 - 2 * s0) =
          binaryEntropy (2 * s0) + 2 * s0 := by
        simpa [negPLogP, not_le.mpr hs0_pos, not_le.mpr h12s0] using h1
      simp only [not_le.mpr hs0_pos, not_le.mpr h12s0, ↓reduceIte]
      linarith
    have hflagH_1 : ∑ f : Bool × Bool, negPLogP (flagMaskedPflag s0 s1 false false true f.1 f.2) =
        binaryEntropy s1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, flagMaskedPflag, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        and_self, and_false, false_and]
      have h0 : negPLogP 0 = 0 := by unfold negPLogP; simp
      simp only [h0, add_zero, zero_add]
      unfold binaryEntropy; rw [add_comm]
    have hflagH_ne : ∀ e₁ e₂ z : Bool, ¬(e₁ = false ∧ e₂ = false) →
        ∑ f : Bool × Bool, negPLogP (flagMaskedPflag s0 s1 e₁ e₂ z f.1 f.2) = 0 := by
      intro e₁ e₂ z hne
      rw [Fintype.sum_prod_type]
      simp [flagMaskedPflag, hne, negPLogP, log2]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext x
      rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      hflagH_0, hflagH_1,
      hflagH_ne false true false (by decide), hflagH_ne false true true (by decide),
      hflagH_ne true false false (by decide), hflagH_ne true false true (by decide),
      hflagH_ne true true false (by decide), hflagH_ne true true true (by decide),
      mul_zero, add_zero, zero_add]
    have hPb00 : Pback.pmf ((false, false), (false, false)) = (1 - p') / 2 * a := by
      change (1 - p') / 2 * (1 - D) * (1 - D) = (1 - p') / 2 * (1 - D) ^ 2; ring
    have hPb11 : Pback.pmf ((true, true), (true, true)) = (1 - p') / 2 * a := by
      change (1 - p') / 2 * (1 - D) * (1 - D) = (1 - p') / 2 * (1 - D) ^ 2; ring
    have hPb01 : Pback.pmf ((false, true), (false, true)) = p' / 2 * a := by
      change p' / 2 * (1 - D) * (1 - D) = p' / 2 * (1 - D) ^ 2; ring
    have hPb10 : Pback.pmf ((true, false), (true, false)) = p' / 2 * a := by
      change p' / 2 * (1 - D) * (1 - D) = p' / 2 * (1 - D) ^ 2; ring
    rw [hPb00, hPb11, hPb01, hPb10]
    ring
  have hH1 : shannonEntropy (QXf.map (fun s => (s.1.2, s.2))) - shannonEntropy Pback.snd =
      (1 - p') * (binaryEntropy (2 * a * s0) + 2 * a * s0) + p' * binaryEntropy (a * s1) := by
    have hPback_snd : Pback.snd = dsbsDist p' hp'0.le hp'1.le := by
      refine probDist_ext fun ⟨y₁, y₂⟩ => ?_
      unfold ProbDist.snd Pback centralizedBackwardDist; dsimp only
      rw [Fintype.sum_prod_type]
      cases y₁ <;> cases y₂ <;> simp <;> ring
    let cF : Bool → Bool → Bool → ℝ := fun zhat f₁ f₂ =>
      if zhat = false then
        if f₁ = false ∧ f₂ = true then a * s0
        else if f₁ = true ∧ f₂ = false then a * s0
        else if f₁ = true ∧ f₂ = true then 1 - 2 * a * s0
        else 0
      else
        if f₁ = false ∧ f₂ = false then a * s1
        else if f₁ = true ∧ f₂ = true then 1 - a * s1
        else 0
    have hcF_sum : ∀ zhat : Bool, ∑ f₁ : Bool, ∑ f₂ : Bool, cF zhat f₁ f₂ = 1 := by
      intro zhat; cases zhat <;> simp [cF] <;> ring
    have hcF_pmf : ∀ xh f : Bool × Bool,
        (QXf.map (fun s => (s.1.2, s.2))).pmf (xh, f) = Pback.snd.pmf xh * cF (xor xh.1 xh.2) f.1 f.2 := by
      intro ⟨xh₁, xh₂⟩ ⟨f₁, f₂⟩
      classical
      rw [hPback_snd]
      have hsum : (QXf.map (fun s => (s.1.2, s.2))).pmf ((xh₁, xh₂), (f₁, f₂)) =
          ∑ x : Bool × Bool, QXf.pmf ((x, (xh₁, xh₂)), (f₁, f₂)) := by
        unfold ProbDist.map; dsimp only
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (xh₁, xh₂)]
        · rw [Finset.sum_eq_single (f₁, f₂)]
          · simp
          · intro f' _ hf'; simp [Prod.mk.injEq, hf']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Fintype.sum_prod_type]
      simp_rw [hQXf_pmf]
      cases xh₁ <;> cases xh₂ <;> cases f₁ <;> cases f₂ <;>
        simp [Pback, centralizedBackwardDist, dsbsDist, flagMaskedPflag, cF, a] <;> ring
    unfold shannonEntropy
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    have hterm : ∀ xh : Bool × Bool,
        (∑ f : Bool × Bool, negPLogP ((QXf.map (fun s => (s.1.2, s.2))).pmf (xh, f))) - negPLogP (Pback.snd.pmf xh) =
        Pback.snd.pmf xh * (∑ f : Bool × Bool, negPLogP (cF (xor xh.1 xh.2) f.1 f.2)) := by
      intro xh
      have h1 : ∀ f : Bool × Bool, negPLogP ((QXf.map (fun s => (s.1.2, s.2))).pmf (xh, f)) =
          Pback.snd.pmf xh * negPLogP (cF (xor xh.1 xh.2) f.1 f.2) +
          cF (xor xh.1 xh.2) f.1 f.2 * negPLogP (Pback.snd.pmf xh) := by
        intro f; rw [hcF_pmf]
        refine hscale _ _ (Pback.snd.nonneg xh) ?_
        dsimp only [cF]; split_ifs <;> nlinarith [hs0_pos, hs1_pos, ha0, ha_le, hs0_le, hs1_le]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Fintype.sum_prod_type, hcF_sum]
      ring
    simp_rw [hterm]
    have hcF_H0 : ∑ f : Bool × Bool, negPLogP (cF false f.1 f.2) =
        binaryEntropy (2 * a * s0) + 2 * a * s0 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, cF, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        and_self, and_false, false_and, negPLogP, le_refl, add_zero]
      have has0_pos : 0 < a * s0 := mul_pos ha0 hs0_pos
      have h2as0_pos : 0 < 2 * a * s0 := by linarith
      have h12as0 : 0 < 1 - 2 * a * s0 := by nlinarith
      have hhalf : negPLogP (a * s0) = a * s0 + negPLogP (2 * a * s0) / 2 := by
        simp only [negPLogP, not_le.mpr has0_pos, not_le.mpr h2as0_pos, ↓reduceIte, log2]
        rw [show 2 * a * s0 = 2 * (a * s0) by ring, Real.log_mul two_ne_zero has0_pos.ne']
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hlog2]; ring
      have h1 : negPLogP (a * s0) + negPLogP (a * s0) + negPLogP (1 - 2 * a * s0) =
          binaryEntropy (2 * a * s0) + 2 * a * s0 := by
        rw [hhalf]; unfold binaryEntropy; ring
      have h1' : -(a * s0 * log2 (a * s0)) + -(a * s0 * log2 (a * s0)) +
          (2 * a * s0 - 1) * log2 (1 - 2 * a * s0) = binaryEntropy (2 * a * s0) + 2 * a * s0 := by
        simpa [negPLogP, not_le.mpr has0_pos, not_le.mpr h12as0] using h1
      simp only [not_le.mpr has0_pos, not_le.mpr h12as0, ↓reduceIte]
      linarith
    have hcF_H1 : ∑ f : Bool × Bool, negPLogP (cF true f.1 f.2) = binaryEntropy (a * s1) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, cF, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        and_self, and_false, false_and]
      have h0 : negPLogP 0 = 0 := by unfold negPLogP; simp
      simp only [h0, add_zero, zero_add]
      unfold binaryEntropy; rw [add_comm]
    rw [hPback_snd, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      hcF_H0, hcF_H1, dsbsDist, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    ring
  rw [hH1, hH2]; ring

set_option maxHeartbeats 1600000 in
/-- Analytic `O_p(D²)` + `O_p(D³)` upper bound on the exact mutual information excess. -/
lemma flagMaskedDist_mi_excess_bound {p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hD0 : 0 < D) (hD_le : D ≤ p * (1 - p) / 32) :
    let q := 2 * D * (1 - D)
    let p' := (p - q) / (1 - 2 * q)
    let Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
    let s0 := Δ / ((1 - p') * (1 - D) ^ 2 / (1 - p))
    let s1 := Δ / (p' * (1 - D) ^ 2 / p)
    let a := (1 - D) ^ 2
    (1 - p') * (binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0)) +
    p' * (binaryEntropy (a * s1) - a * binaryEntropy s1) ≤
      (2 * (2 - p) * (oddsRatio p - (oddsRatio p)⁻¹) / Real.log 2) * D ^ 2 +
      (1000 / (p ^ 2 * (1 - p) ^ 2 * Real.log 2)) * D ^ 3 := by
  set q := 2 * D * (1 - D)
  set p' := (p - q) / (1 - 2 * q)
  set Δ := D * (1 - p - binaryConv p' D) / (p * (1 - p))
  set q00_0 := (1 - p') * (1 - D) ^ 2 / (1 - p)
  set q00_1 := p' * (1 - D) ^ 2 / p
  set s0 := Δ / q00_0
  set s1 := Δ / q00_1
  set a := (1 - D) ^ 2
  set Rdiff := oddsRatio p - (oddsRatio p)⁻¹
  have h1p_pos : 0 < 1 - p := by linarith
  have hD_p : D ≤ p / 32 := by nlinarith
  have hDlt : D < 1 / 2 := by linarith
  have hq_pos : 0 < q := by dsimp only [q]; nlinarith
  have hq_le : q ≤ 2 * D := by dsimp only [q]; nlinarith
  have hq_lt : q < p := by dsimp only [q]; nlinarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hp'_ge : p / 2 ≤ p' := by dsimp only [p']; rw [le_div_iff₀ h12q]; nlinarith
  have hp'_lt : p' < p := by dsimp only [p']; rw [div_lt_iff₀ h12q]; nlinarith
  have h1mD_ge : 1 / 2 ≤ 1 - D := by linarith
  have hq00_0_ge : 1 / 4 ≤ q00_0 := by dsimp only [q00_0]; rw [le_div_iff₀ h1p_pos]; nlinarith
  have hq00_1_ge : 1 / 8 ≤ q00_1 := by dsimp only [q00_1]; rw [le_div_iff₀ hp0]; nlinarith
  have hq00_0_pos : 0 < q00_0 := lt_of_lt_of_le (by norm_num) hq00_0_ge
  have hq00_1_pos : 0 < q00_1 := lt_of_lt_of_le (by norm_num) hq00_1_ge
  have hΔ_le : Δ ≤ D / (p * (1 - p)) := by
    dsimp only [Δ]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hp0 h1p_pos).le
    have : 0 ≤ binaryConv p' D := by unfold binaryConv; nlinarith
    nlinarith
  have hΔ_pos : 0 < Δ := by
    dsimp only [Δ]
    have hpd : binaryConv p' D < p := by
      have hconv : binaryConv p' q = p := by
        unfold binaryConv; have h1 : p' * (1 - 2 * q) = p - q := div_mul_cancel₀ _ h12q.ne'; linarith
      have : D < q := by dsimp only [q]; nlinarith
      unfold binaryConv at hconv ⊢; nlinarith
    exact div_pos (mul_pos hD0 (by linarith)) (mul_pos hp0 h1p_pos)
  have hD_pp : D / (p * (1 - p)) ≤ 1 / 32 := by rw [div_le_iff₀ (mul_pos hp0 h1p_pos)]; linarith
  have hs0_le : 2 * s0 ≤ 1 / 4 := by dsimp only [s0]; rw [mul_div_assoc', div_le_iff₀ hq00_0_pos]; linarith
  have hs1_le : s1 ≤ 1 / 4 := by dsimp only [s1]; rw [div_le_iff₀ hq00_1_pos]; linarith
  have hs0_pos : 0 < s0 := div_pos hΔ_pos hq00_0_pos
  have hs1_pos : 0 < s1 := div_pos hΔ_pos hq00_1_pos
  have ha0 : 0 < a := sq_pos_of_pos (by linarith : 0 < 1 - D)
  have ha1 : a ≤ 1 := by dsimp only [a]; nlinarith
  have h1a : 1 - a ≤ 2 * D := by dsimp only [a]; nlinarith [sq_nonneg D]
  have hlog_ub : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → log2 (1 / (1 - x)) ≤ (x + 2 * x ^ 2) / Real.log 2 := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x := by linarith
    unfold log2
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos h1x)
    have h2 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [h1x.ne']; ring
    rw [h2] at h1
    have h3 : x / (1 - x) ≤ x + 2 * x ^ 2 := by rw [div_le_iff₀ h1x]; nlinarith [sq_nonneg x]
    linarith
  have hl1 := (h_scale_bound ha0 ha1 (by linarith : 0 ≤ 2 * s0) (by linarith : 2 * s0 < 1)).2
  have hl2 := (h_scale_bound ha0 ha1 hs1_pos.le (by linarith : s1 < 1)).2
  have hb1 := hlog_ub (2 * s0) (by linarith) (by linarith)
  have hb2 := hlog_ub s1 hs1_pos.le (by linarith)
  have hRdiff_pos : 0 < Rdiff := by
    unfold Rdiff oddsRatio
    have h1 : 1 < (1 - p) / p := by rw [one_lt_div hp0]; linarith
    linarith [inv_lt_one_of_one_lt₀ h1]
  have hRdiff_eq : Rdiff = (1 - 2 * p) / (p * (1 - p)) := by
    dsimp only [Rdiff]; unfold oddsRatio
    calc (1 - p) / p - ((1 - p) / p)⁻¹
        = (1 - p) / p - p / (1 - p) := by rw [inv_div]
      _ = ((1 - p) * (1 - p) - p * p) / (p * (1 - p)) := by rw [div_sub_div _ _ hp0.ne' h1p_pos.ne']
      _ = (1 - 2 * p) / (p * (1 - p)) := by ring
  have hp_diff : p - p' ≤ 2 * D := by
    have h1 : p - 2 * D ≤ p' := by
      dsimp only [p']; rw [le_div_iff₀ h12q]; nlinarith [hq_pos, hq_le]
    linarith
  have hΔ_exp : Δ ≤ Rdiff * D + 2 * D ^ 2 / (p * (1 - p)) := by
    have hconv_ge : p' ≤ binaryConv p' D := by unfold binaryConv; nlinarith
    have hnum : 1 - p - binaryConv p' D ≤ (1 - 2 * p) + 2 * D := by linarith
    dsimp only [Δ]; rw [hRdiff_eq]
    rw [show (1 - 2 * p) / (p * (1 - p)) * D + 2 * D ^ 2 / (p * (1 - p)) =
        (D * ((1 - 2 * p) + 2 * D)) / (p * (1 - p)) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hD0.le) (mul_pos hp0 h1p_pos).le
  have hq00_0_lb : 1 - 2 * D ≤ q00_0 := by
    dsimp only [q00_0]; rw [le_div_iff₀ h1p_pos]; nlinarith [sq_nonneg D]
  have hq00_1_lb : 1 - 4 * D / p ≤ q00_1 := by
    have hp'_ratio : 1 - 2 * D / p ≤ p' / p := by
      rw [le_div_iff₀ hp0]; dsimp only [p', q]; rw [le_div_iff₀ h12q]
      have : (1 - 2 * D / p) * p = p - 2 * D := by field_simp [hp0.ne']
      nlinarith
    dsimp only [q00_1]
    have h1 : (1 - 2 * D / p) * (1 - 2 * D) ≤ (p' / p) * (1 - D) ^ 2 :=
      mul_le_mul hp'_ratio (by nlinarith) (by linarith) (by positivity)
    have h2 : 1 - 4 * D / p ≤ (1 - 2 * D / p) * (1 - 2 * D) := by
      have hDp : 2 * D ≤ 2 * D / p := by rw [le_div_iff₀ hp0]; nlinarith
      have hprod : 0 ≤ (2 * D / p) * (2 * D) := by positivity
      linarith [show (1 - 2 * D / p) * (1 - 2 * D) = 1 - 2 * D / p - 2 * D + (2 * D / p) * (2 * D) by ring,
        show 4 * D / p = 2 * D / p + 2 * D / p by ring]
    exact (le_trans h2 h1).trans_eq (by ring)
  have hs0_ub : s0 ≤ Rdiff * D + 10 * D ^ 2 / (p * (1 - p)) := by
    have h1 : s0 - Δ = Δ * (1 - q00_0) / q00_0 := by dsimp only [s0]; field_simp [hq00_0_pos.ne']
    have h2 : Δ * (1 - q00_0) / q00_0 ≤ Δ * (2 * D) / (1 / 4) :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΔ_pos.le) hq00_0_pos.le)
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hq00_0_ge)
    have h3 : Δ * (2 * D) / (1 / 4) ≤ 8 * D ^ 2 / (p * (1 - p)) := by
      have := mul_le_mul_of_nonneg_right hΔ_le (by positivity : 0 ≤ 8 * D)
      linarith [show Δ * (2 * D) / (1 / 4) = Δ * (8 * D) by ring,
        show D / (p * (1 - p)) * (8 * D) = 8 * D ^ 2 / (p * (1 - p)) by ring]
    linarith [show 2 * D ^ 2 / (p * (1 - p)) + 8 * D ^ 2 / (p * (1 - p)) = 10 * D ^ 2 / (p * (1 - p)) by ring]
  have hs1_ub : s1 ≤ Rdiff * D + 34 * D ^ 2 / (p ^ 2 * (1 - p)) := by
    have h1 : s1 - Δ = Δ * (1 - q00_1) / q00_1 := by dsimp only [s1]; field_simp [hq00_1_pos.ne']
    have h2 : Δ * (1 - q00_1) / q00_1 ≤ Δ * (4 * D / p) / (1 / 8) :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΔ_pos.le) hq00_1_pos.le)
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hq00_1_ge)
    have h3 : Δ * (4 * D / p) / (1 / 8) ≤ 32 * D ^ 2 / (p ^ 2 * (1 - p)) := by
      have := mul_le_mul_of_nonneg_right hΔ_le (by positivity : 0 ≤ 32 * D / p)
      have e1 : Δ * (4 * D / p) / (1 / 8) = Δ * (32 * D / p) := by ring
      have e2 : D / (p * (1 - p)) * (32 * D / p) = 32 * D ^ 2 / (p ^ 2 * (1 - p)) := by rw [div_mul_div_comm]; ring
      linarith
    have h4 : 2 * D ^ 2 / (p * (1 - p)) ≤ 2 * D ^ 2 / (p ^ 2 * (1 - p)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith [show 2 * D ^ 2 / (p ^ 2 * (1 - p)) + 32 * D ^ 2 / (p ^ 2 * (1 - p)) = 34 * D ^ 2 / (p ^ 2 * (1 - p)) by ring]
  have hs0_crude : s0 ≤ 4 * D / (p * (1 - p)) := by
    dsimp only [s0]
    exact le_trans (div_le_div_of_nonneg_right hΔ_le hq00_0_pos.le)
      (le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hq00_0_ge) (by ring_nf; exact le_rfl))
  have hs1_crude : s1 ≤ 8 * D / (p * (1 - p)) := by
    dsimp only [s1]
    exact le_trans (div_le_div_of_nonneg_right hΔ_le hq00_1_pos.le)
      (le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hq00_1_ge) (by ring_nf; exact le_rfl))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hstep1 : (1 - p') * (binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0)) +
      p' * (binaryEntropy (a * s1) - a * binaryEntropy s1) ≤
      (2 * D / Real.log 2) * ((1 - p') * (2 * s0 + 8 * s0 ^ 2) + p' * (s1 + 2 * s1 ^ 2)) := by
    have hA : (1 - p') * (binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0)) ≤
        (2 * D / Real.log 2) * ((1 - p') * (2 * s0 + 8 * s0 ^ 2)) := by
      have h1 : binaryEntropy (2 * a * s0) - a * binaryEntropy (2 * s0) ≤
          (2 * D) * ((2 * s0 + 2 * (2 * s0) ^ 2) / Real.log 2) := by
        rw [show 2 * a * s0 = a * (2 * s0) by ring]
        exact le_trans hl1 (mul_le_mul h1a hb1 (by unfold log2; refine div_nonneg (Real.log_nonneg ?_) hlog2.le; rw [one_le_div (by linarith)]; linarith) (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - p' by linarith)
      linarith [show (1 - p') * (2 * D * ((2 * s0 + 2 * (2 * s0) ^ 2) / Real.log 2)) =
          (2 * D / Real.log 2) * ((1 - p') * (2 * s0 + 8 * s0 ^ 2)) by ring]
    have hB : p' * (binaryEntropy (a * s1) - a * binaryEntropy s1) ≤
        (2 * D / Real.log 2) * (p' * (s1 + 2 * s1 ^ 2)) := by
      have h1 : binaryEntropy (a * s1) - a * binaryEntropy s1 ≤
          (2 * D) * ((s1 + 2 * s1 ^ 2) / Real.log 2) :=
        le_trans hl2 (mul_le_mul h1a hb2 (by unfold log2; refine div_nonneg (Real.log_nonneg ?_) hlog2.le; rw [one_le_div (by linarith)]; linarith) (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p' by linarith)
      linarith [show p' * (2 * D * ((s1 + 2 * s1 ^ 2) / Real.log 2)) =
          (2 * D / Real.log 2) * (p' * (s1 + 2 * s1 ^ 2)) by ring]
    linarith
  have hinner_ub : (1 - p') * (2 * s0 + 8 * s0 ^ 2) + p' * (s1 + 2 * s1 ^ 2) ≤
      (2 - p) * Rdiff * D + 500 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) := by
    have h2mp' : 2 - p' ≤ (2 - p) + 2 * D := by linarith
    have hR_le : Rdiff ≤ 1 / (p * (1 - p)) := by
      rw [hRdiff_eq]; exact div_le_div_of_nonneg_right (by linarith) (mul_pos hp0 h1p_pos).le
    have hden_pos : 0 < p ^ 2 * (1 - p) ^ 2 := by positivity
    have hs0_sq : s0 ^ 2 ≤ 16 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) :=
      (pow_le_pow_left₀ hs0_pos.le hs0_crude 2).trans_eq (by rw [div_pow]; ring)
    have hs1_sq : s1 ^ 2 ≤ 64 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) :=
      (pow_le_pow_left₀ hs1_pos.le hs1_crude 2).trans_eq (by rw [div_pow]; ring)
    have hp1p_le1 : p * (1 - p) ≤ 1 := mul_le_of_le_one_right hp0.le (by linarith) |>.trans (by linarith)
    have hden_le1 : p ^ 2 * (1 - p) ^ 2 ≤ p * (1 - p) := by
      have := mul_le_of_le_one_right (mul_nonneg hp0.le h1p_pos.le) hp1p_le1
      linarith [show (p * (1 - p)) * (p * (1 - p)) = p ^ 2 * (1 - p) ^ 2 by ring]
    have hden_le2 : p ^ 2 * (1 - p) ^ 2 ≤ p ^ 2 * (1 - p) := by
      have := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (a := 1 - p) (b := 1 - p) h1p_pos.le (by linarith)) (sq_nonneg p)
      linarith [show p ^ 2 * ((1 - p) * (1 - p)) = p ^ 2 * (1 - p) ^ 2 by ring]
    have h20 : 20 * D ^ 2 / (p * (1 - p)) ≤ 20 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le1
    have h34 : 34 * D ^ 2 / (p ^ 2 * (1 - p)) ≤ 34 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hden_le2
    have h2D_R : 2 * D * Rdiff * D ≤ 2 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) := by
      have h1 : 2 * D * Rdiff * D ≤ 2 * D ^ 2 / (p * (1 - p)) := by
        have := mul_le_mul_of_nonneg_left hR_le (by positivity : 0 ≤ 2 * D ^ 2)
        linarith [show 2 * D ^ 2 * (1 / (p * (1 - p))) = 2 * D ^ 2 / (p * (1 - p)) by ring]
      exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le1)
    have hlin : (1 - p') * (2 * s0) + p' * s1 ≤
        (2 - p') * Rdiff * D + 54 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) := by
      have h1 : (1 - p') * (2 * s0) ≤ (1 - p') * (2 * Rdiff * D + 20 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [hs0_ub, h20, show 2 * (10 * D ^ 2 / (p * (1 - p))) = 20 * D ^ 2 / (p * (1 - p)) by ring]) (by linarith)
      have h2 : p' * s1 ≤ p' * (Rdiff * D + 34 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [hs1_ub, h34]) (by linarith)
      have h3 : (1 - p') * (20 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2)) ≤ 20 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      have h4 : p' * (34 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2)) ≤ 34 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) :=
        mul_le_of_le_one_left (by positivity) (by linarith)
      linarith [show (1 - p') * (2 * Rdiff * D) + p' * (Rdiff * D) = (2 - p') * Rdiff * D by ring,
        show 20 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) + 34 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) = 54 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) by ring]
    have hquad : (1 - p') * (8 * s0 ^ 2) + p' * (2 * s1 ^ 2) ≤ 256 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) := by
      have h1 : (1 - p') * (8 * s0 ^ 2) ≤ 1 * (8 * (16 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2))) :=
        mul_le_mul (by linarith) (by linarith [hs0_sq]) (by positivity) zero_le_one
      have h2 : p' * (2 * s1 ^ 2) ≤ 1 * (2 * (64 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2))) :=
        mul_le_mul (by linarith) (by linarith [hs1_sq]) (by positivity) zero_le_one
      linarith [show 1 * (8 * (16 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2))) + 1 * (2 * (64 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2))) =
          256 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) by ring]
    have h2mp'_mul : (2 - p') * Rdiff * D ≤ (2 - p) * Rdiff * D + 2 * D * Rdiff * D := by
      have := mul_le_mul_of_nonneg_right h2mp' (mul_nonneg hRdiff_pos.le hD0.le)
      linarith [show ((2 - p) + 2 * D) * (Rdiff * D) = (2 - p) * Rdiff * D + 2 * D * Rdiff * D by ring,
        show (2 - p') * (Rdiff * D) = (2 - p') * Rdiff * D by ring]
    have h500 : 54 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) + 256 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) +
        2 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) ≤ 500 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) := by
      have hnn : 0 ≤ D ^ 2 / (p ^ 2 * (1 - p) ^ 2) := by positivity
      linarith [show 54 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) + 256 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) +
          2 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) = 312 * (D ^ 2 / (p ^ 2 * (1 - p) ^ 2)) by ring,
        show 500 * D ^ 2 / (p ^ 2 * (1 - p) ^ 2) = 500 * (D ^ 2 / (p ^ 2 * (1 - p) ^ 2)) by ring]
    linarith
  have hfin := le_trans hstep1 (mul_le_mul_of_nonneg_left hinner_ub (by positivity))
  dsimp only [Rdiff] at hfin ⊢
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
  have hden_ne : p ^ 2 * (1 - p) ^ 2 ≠ 0 := by positivity
  exact hfin.trans_eq (by field_simp [hlog2_ne, hden_ne]; ring)

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
