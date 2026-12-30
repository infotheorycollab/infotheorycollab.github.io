import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAndFullAlphabet

/-! The multistage concatenation and absolute additive cost in Theorem 3. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Each directed arc that touches `v` counts once toward its incident degree. -/
def demandIncidentDegree {V : Type*} [Fintype V] (H : DiGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (H.edge v)).card + (Finset.univ.filter (fun u => H.edge u v)).card

/-- The demands left after applying a list of permutation columns. -/
def residualDemand {V : Type*} (T H : DiGraph V) {k : ℕ} (π : Fin k → Equiv.Perm V) : DiGraph V where
  edge u v := H.edge u v ∧ ∀ i : Fin k, ¬ T.edge (π i u) (π i v)
  irrefl u h := H.irrefl u h.1

/-- A second cover for the residual demands extends the permutation schedule. -/
theorem permCover_concat {V : Type*} (T H : DiGraph V) {k l : ℕ}
    (π : Fin k → Equiv.Perm V) (ψ : Fin l → Equiv.Perm V)
    (hψ : PermCoversDemand T (residualDemand T H π) l ψ) :
    PermCoversDemand T H (k + l) (Fin.addCases π ψ) := by
  intro u v huv
  by_cases h : ∃ i : Fin k, T.edge (π i u) (π i v)
  · obtain ⟨i, hi⟩ := h
    exact ⟨i.castAdd l, by simpa using hi⟩
  · obtain ⟨j, hj⟩ := hψ u v ⟨huv, fun i hi => h ⟨i, hi⟩⟩
    exact ⟨j.natAdd k, by simpa using hj⟩

/-- An explicit bounded potential pays for all the degree-reduction errors,
using the decrease from `d` to at most `d/2` at each stage. -/
theorem coverStage_potential_budget {p d d' : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 4)
    (hd : 1 ≤ d) (hd' : 1 ≤ d') {k : ℕ} (hStep : d' ≤ d * p ^ k * (1 + 5 * d ^ (-(1 / 8 : ℝ))))
    (hDecay : d' ≤ d / 2) :
    let B := 5 / (((2 : ℝ) ^ (1 / 8 : ℝ) - 1) * Real.log (4 / 3))
    (k : ℝ) + Real.log d' / Real.log (1 / p) - B * d' ^ (-(1 / 8 : ℝ)) ≤
      Real.log d / Real.log (1 / p) - B * d ^ (-(1 / 8 : ℝ)) := by
  intro B
  have hdp := zero_lt_one.trans_le hd
  have hd'p := zero_lt_one.trans_le hd'
  have hpp : 0 < p := by linarith
  have hl0 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hl : Real.log (4 / 3 : ℝ) ≤ Real.log (1 / p) := Real.log_le_log (by norm_num)
    (by rw [le_div_iff₀ hpp]; linarith)
  have hlog := hl0.trans_le hl
  have h2pow : (1 : ℝ) < (2 : ℝ) ^ (1 / 8 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hDiff : 0 < (2 : ℝ) ^ (1 / 8 : ℝ) - 1 := sub_pos.mpr h2pow
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : d ^ (-(1 / 8 : ℝ)) * (2 : ℝ) ^ (1 / 8 : ℝ) ≤ d' ^ (-(1 / 8 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hd'p hDecay (by norm_num : (-(1 / 8) : ℝ) ≤ 0)
    rw [Real.div_rpow hdp.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h
    exact h
  have hPay : 5 * d ^ (-(1 / 8 : ℝ)) / Real.log (1 / p) ≤
      B * (d' ^ (-(1 / 8 : ℝ)) - d ^ (-(1 / 8 : ℝ))) := by
    have hdiff : (((2 : ℝ) ^ (1 / 8 : ℝ)) - 1) * d ^ (-(1 / 8 : ℝ)) ≤
        d' ^ (-(1 / 8 : ℝ)) - d ^ (-(1 / 8 : ℝ)) := by linarith only [hpow]
    calc
      _ ≤ 5 * d ^ (-(1 / 8 : ℝ)) / Real.log (4 / 3) := div_le_div_of_nonneg_left (by positivity) hl0 hl
      _ = B * ((((2 : ℝ) ^ (1 / 8 : ℝ)) - 1) * d ^ (-(1 / 8 : ℝ))) := by
        dsimp [B]
        field_simp [hl0.ne', hDiff.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hB.le
  let ds (i : ℕ) := if i = 0 then d else d'
  have hone := multistage_telescoping_bound hp hp' (L := 1) ds (fun _ => k)
    (fun i hi => by by_cases heq : i = 0 <;> simp [ds, heq, hd, hd'])
    (fun i hi => by
      have h : i = 0 := by omega
      subst i
      simpa [ds] using hStep)
    (fun i hi => by
      have h : i = 0 := by omega
      subst i
      simpa [ds] using hDecay)
  simp only [Finset.sum_range_one, ds, ite_true, one_ne_zero, ite_false] at hone
  rw [Real.log_div hdp.ne' hd'p.ne', sub_div] at hone
  linarith only [hone, hPay]

/-- Abstract degree-reduction and bounded-degree cleanup steps suffice for the
full additive-constant covering guarantee up to the maximum degree needed. -/
theorem permCover_of_degree_reduction_bounded {V : Type*} [Fintype V] (T : DiGraph V)
    {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 4) (D R M : ℕ)
    (hSmall : ∀ H : DiGraph V, (∀ v, demandIncidentDegree H v ≤ D) →
      ∃ l ≤ R, ∃ ψ : Fin l → Equiv.Perm V, PermCoversDemand T H l ψ)
    (hBig : ∀ (d : ℕ) (H : DiGraph V), D < d → d ≤ M → (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k d' : ℕ, 1 ≤ d' ∧ 2 * d' ≤ d ∧
        (d' : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        ∃ π : Fin k → Equiv.Perm V, ∀ v, demandIncidentDegree (residualDemand T H π) v ≤ d') :
    let C := (R : ℝ) + 1 + 5 / (((2 : ℝ) ^ (1 / 8 : ℝ) - 1) * Real.log (4 / 3))
    0 < C ∧ ∀ (d : ℕ) (H : DiGraph V), 1 ≤ d → d ≤ M → (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k : ℕ, ∃ π : Fin k → Equiv.Perm V, PermCoversDemand T H k π ∧
        (k : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C := by
  intro C
  let B := 5 / (((2 : ℝ) ^ (1 / 8 : ℝ) - 1) * Real.log (4 / 3))
  have hB : 0 < B := by
    have h₁ := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 8)
    have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    exact div_pos (by norm_num) (mul_pos (sub_pos.mpr h₁) h₂)
  have hC : 0 < C := by change 0 < (R : ℝ) + 1 + B; positivity
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < Real.log (1 / p) := Real.log_pos (by rw [one_lt_div hp0]; linarith)
  have hBudget (d : ℕ) : ∀ (H : DiGraph V), 1 ≤ d → d ≤ M → (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k : ℕ, ∃ π : Fin k → Equiv.Perm V, PermCoversDemand T H k π ∧
        (k : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C - B * (d : ℝ) ^ (-(1 / 8 : ℝ)) := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro H hd hdM hDeg
      by_cases hD : d ≤ D
      · obtain ⟨l, hl, ψ, hψ⟩ := hSmall H (fun v => (hDeg v).trans hD)
        refine ⟨l, ψ, hψ, ?_⟩
        have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have h1 : 0 ≤ Real.log (d : ℝ) / Real.log (1 / p) := div_nonneg (Real.log_nonneg hdr) hl0.le
        have h2 : B * (d : ℝ) ^ (-(1 / 8 : ℝ)) ≤ B := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hdr (by norm_num)) hB.le
        have h3 : (l : ℝ) ≤ R := by exact_mod_cast hl
        change (l : ℝ) ≤ _ + ((R : ℝ) + 1 + B) - B * (d : ℝ) ^ (-(1 / 8 : ℝ))
        linarith only [h1, h2, h3]
      · obtain ⟨k, d', hd', hhalf, hred, π, hπ⟩ := hBig d H (lt_of_not_ge hD) hdM hDeg
        obtain ⟨l, ψ, hψ, hcost⟩ := ih d' (by omega) (residualDemand T H π) hd' (by omega) hπ
        refine ⟨k + l, Fin.addCases π ψ, permCover_concat T H π ψ hψ, ?_⟩
        have hhalf' : (d' : ℝ) ≤ (d : ℝ) / 2 := by
          have h : 2 * (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hhalf
          linarith
        have h := coverStage_potential_budget hp hp' (by exact_mod_cast hd) (by exact_mod_cast hd') hred hhalf'
        change (k : ℝ) + Real.log (d' : ℝ) / Real.log (1 / p) - B * (d' : ℝ) ^ (-(1 / 8 : ℝ)) ≤
          Real.log (d : ℝ) / Real.log (1 / p) - B * (d : ℝ) ^ (-(1 / 8 : ℝ)) at h
        push_cast
        linarith only [h, hcost]
  refine ⟨hC, fun d H hd hdM hDeg => ?_⟩
  obtain ⟨k, π, hπ, hcost⟩ := hBudget d H hd hdM hDeg
  exact ⟨k, π, hπ, hcost.trans (sub_le_self _ (by positivity))⟩

/-- Abstract degree-reduction and bounded-degree cleanup steps suffice for the
full additive-constant covering guarantee. -/
theorem permCover_of_degree_reduction {V : Type*} [Fintype V] (T : DiGraph V)
    {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 4) (D R : ℕ)
    (hSmall : ∀ H : DiGraph V, (∀ v, demandIncidentDegree H v ≤ D) →
      ∃ l ≤ R, ∃ ψ : Fin l → Equiv.Perm V, PermCoversDemand T H l ψ)
    (hBig : ∀ (d : ℕ) (H : DiGraph V), D < d → (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k d' : ℕ, 1 ≤ d' ∧ 2 * d' ≤ d ∧
        (d' : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        ∃ π : Fin k → Equiv.Perm V, ∀ v, demandIncidentDegree (residualDemand T H π) v ≤ d') :
    let C := (R : ℝ) + 1 + 5 / (((2 : ℝ) ^ (1 / 8 : ℝ) - 1) * Real.log (4 / 3))
    0 < C ∧ ∀ (d : ℕ) (H : DiGraph V), 1 ≤ d → (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k : ℕ, ∃ π : Fin k → Equiv.Perm V, PermCoversDemand T H k π ∧
        (k : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C := by
  intro C
  have step (M : ℕ) :=
    permCover_of_degree_reduction_bounded T hp hp' D R M hSmall
      (fun d H hd _ hDeg => hBig d H hd hDeg)
  refine ⟨(step 0).1, ?_⟩
  intro d H hd hDeg
  exact (step d).2 d H hd le_rfl hDeg

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
