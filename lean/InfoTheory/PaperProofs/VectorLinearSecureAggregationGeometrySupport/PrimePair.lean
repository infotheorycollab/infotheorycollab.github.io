import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.HankelPair

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

variable {d K p r : ℕ}

lemma strict (hr : 2 ≤ r) (hd : d = 2*r-2) (hK : d+2 < K) :
    (1:ℝ)/r < 1-(d:ℝ)/K := by
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr0 : (0:ℝ) < r := by linarith
  have he : (d:ℝ)+2 = 2*r := by exact_mod_cast (show d+2 = 2*r by omega)
  have hK' : (d:ℝ)+2 < K := by exact_mod_cast hK
  field_simp
  nlinarith [mul_pos (sub_pos.mpr hr') (sub_pos.mpr hK')]

/-- Theorem 6(a). The order of the private coordinates is immaterial.
Here the first array uses descending powers, and the second swaps the
constant with the middle coefficient. -/
theorem prime_pair [Fact p.Prime] (hr : 2 ≤ r) (hd : d = 2*r-2) (hK : d+2 ≤ K)
    (hp : d.choose (r-1)*K^(r-1) < p) :
    let t (i : Fin K) := ((i.val+1 : ℕ) : ZMod p)
    ∃ a b : VLSAInstance (ZMod p) (K-(d+1)) 1 K,
      ∃ U : AdaptedBasis a d, ∃ V : AdaptedBasis b d,
      (∀ i, U.H1 i 0 = 1) ∧ (∀ i j, U.H2 i j = t i ^ (d-j.val)) ∧
      (∀ i, V.H1 i 0 = t i ^ (r-1)) ∧
      (∀ i j, V.H2 i j = t i ^ ((⟨r-1,by omega⟩ : Fin (d+1)).succAbove j).val) ∧
      Uniform a.F (K-(d+1)) ∧ Uniform (stackMatrix a.F a.G) (K-d) ∧
      Uniform b.F (K-(d+1)) ∧ Uniform (stackMatrix b.F b.G) (K-d) ∧
      a.R_Z_lin_star = 1 - (d:ℝ)/K ∧
      (fun _ => 1/(r:ℝ)) ∈ b.R_lin_single r ∧ b.R_Z_lin_star ≤ 1/(r:ℝ) ∧
      (d+2 < K → b.R_Z_lin_star < a.R_Z_lin_star) ∧
      (K = 3*d → ((d:ℝ)+2)/3 * b.R_Z_lin_star ≤ a.R_Z_lin_star) := by
  intro t
  have hk : K < p := by
    have hc : 1 ≤ d.choose (r-1) := Nat.choose_pos (by omega)
    have hpw : K^1 ≤ K^(r-1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hpw
    exact (hpw.trans (Nat.le_mul_of_pos_left _ hc)).trans_lt hp
  have ht' (i : Fin K) : (t i).val = i.val + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have ht : Function.Injective t := by
    intro i j he
    have hh := congrArg ZMod.val he
    rw [ht',ht'] at hh; omega
  have hn (i : Fin K) : t i ≠ 0 := by
    intro he; have hh := ht' i; rw [he,ZMod.val_zero] at hh;omega
  have hc (e : Fin d ↪ Fin K) : (rootForm (t ∘ e)).coeff (r-1) ≠ 0 :=
    coefficient_nonzero (r-1) (by omega) (fun i => (e i).val+1)
      (fun _ => Nat.succ_pos _) (fun i => (e i).isLt) hp
  obtain ⟨a,U,h1,h2,hF,hG,ha⟩ := inside t ht hn hK
  obtain ⟨b,V,hv,hv2,hF',hG',hs,hb⟩ := middle t ht hK hr hd hc
  refine ⟨a,b,U,V,h1,h2,hv,hv2,hF,hG,hF',hG',ha,hs,hb,?_,?_⟩
  · intro h; rw [ha]; exact hb.trans_lt (strict hr hd h)
  · intro h
    rw [ha,show (K:ℝ) = ((3*d : ℕ):ℝ) by exact_mod_cast h]
    have hdp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hrp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have he : (d:ℝ)+2 = 2*r := by exact_mod_cast (show d+2 = 2*r by omega)
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    rw [he]
    push_cast
    field_simp
    <;> linarith
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.UniformInstance
