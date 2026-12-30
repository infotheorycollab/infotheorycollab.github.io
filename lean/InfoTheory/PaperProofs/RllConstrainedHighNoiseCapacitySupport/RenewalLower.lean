import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalAreaLimit

/-! Matching lower bound of Theorem 4 from the exact lag moments
and the finite-past converse, tested out to twice the cell scale. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset Filter
open scoped Topology
noncomputable section

def renewalCost (F : ℝ → ℝ) (N : ℕ) (r : ℝ) :=
  (renewalA N)^2/(2*r^2)+r*renewalJ F N

def renewalMinorant (x b d J : ℝ) :=
  (1-4*b*x^2)*(d^2/2)+b*J-4*b^2*x^2

lemma renewal_finite_lower {L : ℕ} (hL : 0 < L) {S : StationaryInput}
    {t Δ : ℝ} (ht : 0 < t) {F : ℝ → ℝ} (h : PairWitness S F t Δ)
    (hs : 2*((L:ℝ)/corrScale t)*(t^(1/3:ℝ))^2 ≤ 1/2) :
    renewalMinorant (t^(1/3:ℝ)) ((L:ℝ)/corrScale t) (corrScale t*S.bias)
      ((∑ j ∈ range (2*L), F (S.r (j+1)))/(L:ℝ)) ≤ Δ/t^(5/3:ℝ) := by
  have hx := Real.rpow_pos_of_pos ht (1/3:ℝ)
  obtain ⟨h3,h5⟩ := first_order_scale ht
  rw [corrScale,Real.rpow_neg ht.le,div_inv_eq_mul] at hs
  have he : (↑(2*L:ℕ):ℝ)*t = 2*((L:ℝ)*t^(1/3:ℝ))*(t^(1/3:ℝ))^2 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linear_combination -(2*(L:ℝ))*h3
  apply (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
  refine le_trans (le_of_eq ?_) (h.pair (2*L) (by omega) (he.trans_le hs))
  rw [renewalMinorant,corrScale,Real.rpow_neg ht.le,div_inv_eq_mul,← h5,
    Nat.cast_mul,Nat.cast_ofNat]
  generalize he' : t^(1/3:ℝ) = x at *
  rw [← h3]
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {L : ι → ℕ} {t Δ : ι → ℝ} {r J : ℝ} {F : ℝ → ℝ}

theorem renewal_lower (hF : ShortProfile F J) (n : ℕ)
    (ht : Tendsto t l (𝓝[>] 0)) (hr : 0 < r)
    (hl : Tendsto (fun i => (L i:ℝ)/corrScale (t i)) l (𝓝 r))
    (hw : ∀ i, PairWitness (renewalSource n (L i)) F (t i) (Δ i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, renewalCost F (n+1) r-ε ≤ Δ i/(t i)^(5/3:ℝ) := by
  have hx := (ht.mono_right nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by norm_num : (0:ℝ)<1/3)
  have hL := renewal_scale_large ht hr hl
  have hd := renewal_scaled_defect n ht hr hl
  have hJ := renewal_lag_limit hF n hL
  have hu := (((hl.const_mul 2).mul (hx.pow 2)).eventually
    (gt_mem_nhds (show 2*r*(0:ℝ)^2 < 1/2 by norm_num)))
  have hmin := (((tendsto_const_nhds (x := (1:ℝ))).sub
      ((hl.const_mul 4).mul (hx.pow 2))).mul ((hd.pow 2).div_const 2) |>.add
      (hl.mul hJ)).sub (((hl.pow 2).const_mul 4).mul (hx.pow 2))
  have hlt := hmin.eventually (lt_mem_nhds
    (show renewalCost F (n+1) r-ε < (1-4*r*0^2)*((renewalA (n+1)/r)^2/2)+
      r*renewalJ F (n+1)-4*r^2*0^2 by
        unfold renewalCost
        rw [div_pow]
        field_simp
        nlinarith [mul_pos he (sq_pos_of_pos hr)]))
  filter_upwards [ht.eventually self_mem_nhdsWithin,hL.eventually (eventually_ge_atTop 3),
    hu,hlt] with i hi hli hui hlow
  refine le_trans ?_ (renewal_finite_lower (L := L i) (by omega) hi (hw i) (le_of_lt hui))
  have heq := defect_probability (Blocks.marked_legal (renewal_marked n hli))
  change defectProbability (renewalSource n (L i)) = (renewalSource n (L i)).bias at heq
  rw [← heq]
  exact le_of_lt hlow

end
run_cmd do
  for result in #[``renewal_finite_lower, ``renewal_lower] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
