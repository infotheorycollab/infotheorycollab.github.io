module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Inertia

@[expose] public section

/-! Spectral powers and the common shift identity without a strict positivity assumption. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Testing
open MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B V : Op ι} {d : ι → ℝ} {s r t : ℝ}

def power (A : Op ι) (s : ℝ) : Op ι := by
  classical
  exact if h : A.PosSemidef then
    let V : Op ι := h.isHermitian.eigenvectorUnitary
    V*lawDiag (fun i => h.isHermitian.eigenvalues i ^ s)*Vᴴ else 0

def Petz (A B : Op ι) (s : ℝ) := (power A s * power B (1-s)).trace.re

theorem Eig.power_eq (h : Eig A V d) (ha : A.PosSemidef) (q : ℝ) :
    power A q = V*lawDiag (fun i => d i ^ q)*Vᴴ := by
  let U : Op ι := ha.isHermitian.eigenvectorUnitary
  let e := ha.isHermitian.eigenvalues
  have k : Eig A U e := eig ha.isHermitian
  have hc : lawDiag e*(Uᴴ*V)=(Uᴴ*V)*lawDiag d := by
    have hh : Uᴴ*(U*lawDiag e*Uᴴ)*V=Uᴴ*(V*lawDiag d*Vᴴ)*V := by rw [← h.rep,← k.rep]
    rwa [← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,k.vu,one_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,Matrix.mul_assoc _ Vᴴ,h.vu,mul_one] at hh
  have hf : lawDiag (fun i => e i ^ q)*(Uᴴ*V)=(Uᴴ*V)*lawDiag (fun i => d i ^ q) := by
    ext i j
    have hij := congrArg (fun M : Op ι => M i j) hc
    simp only [lawDiag,diagonal_mul,mul_diagonal] at hij ⊢
    by_cases hz : (Uᴴ*V) i j = 0
    · simp [hz]
    rw [mul_comm] at hij
    have he : e i = d j := by exact_mod_cast mul_left_cancel₀ hz hij
    rw [he,mul_comm]
  unfold power
  rw [dite_eq_left ha]
  change U*lawDiag (fun i => e i ^ q)*Uᴴ = _
  calc
    _ = U*(lawDiag (fun i => e i ^ q)*(Uᴴ*V))*Vᴴ := by
      simp only [Matrix.mul_assoc,h.uv,mul_one]
    _ = _ := by rw [hf,← Matrix.mul_assoc,← Matrix.mul_assoc U,k.uv,one_mul]

theorem trace_power (ha : A.PosSemidef) (q : ℝ) :
    (power A q).trace.re = ∑ i, ha.isHermitian.eigenvalues i ^ q := by
  have h := eig ha.isHermitian
  rw [h.power_eq ha,trace_mul_cycle,h.vu,one_mul,lawDiag,trace_diagonal,← Complex.ofReal_sum,
    Complex.ofReal_re]

theorem scaled_integral (ha : A.PosSemidef) (hs : 0 < s) (hu : s < 1) :
    Integrable (fun t : ℝ => density s t * count ((t : ℂ) • A-1)) ray ∧
    (∫ t : ℝ, density s t * count ((t : ℂ) • A-1) ∂ray) = s*(power A (1-s)).trace.re := by
  have k := fun i => weighted_tail hs hu (ha.eigenvalues_nonneg i)
  simp only [(eig ha.isHermitian).scale,Finset.mul_sum,trace_power ha]
  refine ⟨integrable_finsetSum _ (fun i _ => (k i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (k i).1)]
  exact sum_congr rfl fun i _ => (k i).2

def resolvent (A B : Op ι) (r : ℝ) :=
  CFC.sqrt B * (A+(r : ℂ) • (1 : Op ι))⁻¹ * CFC.sqrt B

theorem whiten (ha : A.PosSemidef) (hb : B.PosSemidef) (hr : 0 < r) :
    (resolvent A B r).PosSemidef ∧
    ∀ t : ℝ, 0 < t → layer ((t : ℂ) • B-A) r=count ((t : ℂ) • resolvent A B r-1) := by
  let H := A+(r : ℂ) • (1 : Op ι)
  let C := CFC.sqrt B
  have hh : H.PosDef := by
    rw [show H=(r : ℂ) • (1 : Op ι)+A from add_comm _ _]
    exact (PosDef.one.smul (show (0:ℂ) < r by exact_mod_cast hr)).add_posSemidef ha
  obtain ⟨G,Z,hgz,hzg,hg,hg2,_⟩ := Helstrom.root_unit hh
  have hc : Cᴴ=C := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hc2 : C*C=B := CFC.sqrt_mul_sqrt_self B hb.nonneg
  have hz : Zᴴ*G=1 := by
    simpa only [conjTranspose_mul,hg,conjTranspose_one] using congrArg Matrix.conjTranspose hgz
  have hm : resolvent A B r=(C*Z)*(C*Z)ᴴ := by
    change C*H⁻¹*C=_
    have hi : H⁻¹=Z*Zᴴ := by
      apply Matrix.inv_eq_left_inv
      rw [← hg2,Matrix.mul_assoc,← Matrix.mul_assoc Zᴴ,hz,one_mul,hzg]
    rw [hi,conjTranspose_mul,hc]
    simp only [Matrix.mul_assoc]
  rw [hm]
  refine ⟨posSemidef_self_mul_conjTranspose _,?_⟩
  intro t ht
  let W := (Real.sqrt t : ℂ) • (C*Z)
  have h1 : Wᴴ*W= (t : ℂ) • (Zᴴ*B*Z) := by
    simp only [W,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
      mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt ht.le,conjTranspose_mul,hc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C C,hc2]
  have h2 : W*Wᴴ= (t : ℂ) • (C*Z*(C*Z)ᴴ) := by
    simp only [W,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
      mul_smul_comm,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt ht.le]
  rw [← h2,← count_switch,h1,layer,sub_sub,← count_congr Z G _ hzg]
  change count (Zᴴ*((t : ℂ) • B-H)*Z) = _
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,← hg2,← Matrix.mul_assoc Zᴴ G,hz,
    one_mul,hgz]

theorem bare_integral (hb : B.PosSemidef) (hs : 0 < s) (hu : s < 1) (hr : 0 < r) :
    Integrable (fun t : ℝ => density s t * layer ((t : ℂ) • B) r) ray ∧
    (∫ t : ℝ, density s t * layer ((t : ℂ) • B) r ∂ray) =
      s*(r^(s-1)*(power B (1-s)).trace.re) := by
  let d := hb.isHermitian.eigenvalues
  have h := eig hb.isHermitian
  have k := fun i => weighted_tail hs hu (div_nonneg (hb.eigenvalues_nonneg i) hr.le)
  have he (t : ℝ) : layer ((t : ℂ) • B) r =
      ∑ i, if 1 < t*(d i/r) then (1 : ℝ) else 0 := by
    simp only [layer,(h.affine t r).count_eq,sub_pos,← mul_div_assoc,lt_div_iff₀ hr,one_mul,d]
  simp only [he,Finset.mul_sum,trace_power hb]
  refine ⟨integrable_finsetSum _ (fun i _ => (k i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (k i).1)]
  apply sum_congr rfl
  intro i _
  rw [(k i).2,Real.div_rpow (hb.eigenvalues_nonneg i) hr.le,
    show s-1=-(1-s) by ring,Real.rpow_neg hr.le]
  ring

def integrand (A B : Op ι) (s r : ℝ) :=
  s*(r^(s-1)*(power B (1-s)).trace.re-(power (resolvent A B r) (1-s)).trace.re)

theorem shift_identity (ha : A.PosSemidef) (hb : B.PosSemidef) (hs : 0 < s) (hu : s < 1) :
    Integrable (integrand A B s) ray ∧ HT A B s = ∫ r, integrand A B s r ∂ray := by
  obtain ⟨hi,he⟩ := swap_integrals ha hb hs hu
  have heq : (fun r => ∫ t, kernel s A B t r ∂ray) =ᵐ[ray] integrand A B s := by
    filter_upwards [ae_ray] with r hr
    obtain ⟨hm,hc⟩ := whiten ha hb hr
    obtain ⟨h1,e1⟩ := bare_integral hb hs hu hr
    obtain ⟨h2,e2⟩ := scaled_integral hm hs hu
    unfold integrand
    rw [mul_sub,← e1,← e2,← integral_sub h1 h2]
    apply integral_congr_ae
    filter_upwards [ae_ray] with t ht
    simp only [kernel,hc t ht,mul_sub]
  exact ⟨hi.congr heq,he.trans (integral_congr_ae heq)⟩
end Testing

open Lean in
run_cmd do
  for n in #[``Testing.Eig.power_eq, ``Testing.shift_identity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Diagonal overlaps and a convergent scalar resolvent difference. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Testing
open MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B V : Op ι} {p q : ι → ℝ} {s r t : ℝ}

theorem diag_eig (p : ι → ℝ) : Eig (lawDiag p) 1 p := ⟨by simp,by simp,by simp⟩

theorem diagonal_min (p q : ι → ℝ) (t : ℝ) :
    minimum (lawDiag p) ((t : ℂ) • lawDiag q) = ∑ i, min (p i) (t*q i) := by
  have h : Eig (lawDiag p-(t : ℂ) • lawDiag q) 1 (fun i => p i-t*q i) := by
    refine ⟨by simp,by simp,?_⟩
    ext i j
    by_cases hi : i=j <;> simp [hi,lawDiag]
  rw [minimum,h.trace_layer,lawDiag,trace_diagonal,← Complex.ofReal_sum,Complex.ofReal_re,
    ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [max_def,min_def]; split_ifs <;> linarith

theorem diagonal_HT (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : 0 < s) (hu : s < 1) :
    HT (lawDiag p) (lawDiag q) s = ∑ i, p i ^ s * q i ^ (1-s) := by
  have h := fun i => weighted_min hs hu (hp i) (hq i)
  simp only [HT,diagonal_min,mul_sum]
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_congr rfl fun i _ => (h i).2

theorem diagonal_Petz (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (s : ℝ) :
    Petz (lawDiag p) (lawDiag q) s = ∑ i, p i ^ s * q i ^ (1-s) := by
  rw [Petz,(diag_eig p).power_eq (Slope.law_psd hp),(diag_eig q).power_eq (Slope.law_psd hq)]
  simp only [one_mul,conjTranspose_one,mul_one,lawDiag,diagonal_mul_diagonal,trace_diagonal,
    ← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re]

def difference (x s r : ℝ) := s*(r^(s-1)-(x+r)^(s-1))

theorem integral_difference {x : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hu : s < 1) :
    Integrable (difference x s) ray ∧ (∫ r, difference x s r ∂ray) = x^s := by
  let p : Fin 1 → ℝ := fun _ => x
  let q : Fin 1 → ℝ := fun _ => 1
  have hp : ∀ i, 0 ≤ p i := fun _ => hx
  have hq : ∀ i, 0 ≤ q i := fun _ => zero_le_one
  obtain ⟨hi,he⟩ := swap_integrals (Slope.law_psd hp) (Slope.law_psd hq) hs hu
  have hf : HT (lawDiag p) (lawDiag q) s = x^s := by simp [diagonal_HT hp hq hs hu,p,q]
  have hh : (fun r => ∫ t, kernel s (lawDiag p) (lawDiag q) t r ∂ray) =ᵐ[ray] difference x s := by
    filter_upwards [ae_ray] with r hr
    have hr' : 0 < x+r := by positivity
    obtain ⟨h1,e1⟩ := weighted_tail hs hu (inv_nonneg.mpr hr.le)
    obtain ⟨h2,e2⟩ := weighted_tail hs hu (inv_nonneg.mpr hr'.le)
    have hw (t : ℝ) : kernel s (lawDiag p) (lawDiag q) t r =
        density s t * (if 1 < t*r⁻¹ then (1 : ℝ) else 0) -
        density s t * (if 1 < t*(x+r)⁻¹ then (1 : ℝ) else 0) := by
      have hk : Eig ((t : ℂ) • lawDiag q-lawDiag p) 1 (fun _ => t-x) := by
        refine ⟨by simp,by simp,?_⟩
        ext i j
        by_cases hij : i=j <;> simp [p,q,hij,lawDiag]
      rw [kernel,layer,layer,((diag_eig q).affine t r).count_eq,hk.shift]
      simp only [← div_eq_mul_inv,lt_div_iff₀ hr,lt_div_iff₀ hr']
      simp [q,lt_sub_iff_add_lt,add_comm x r,mul_sub]
    simp only [hw]
    rw [integral_sub h1 h2,e1,e2,difference,Real.inv_rpow hr.le,Real.inv_rpow hr'.le,
      show s-1 = -(1-s) by ring,Real.rpow_neg hr.le,Real.rpow_neg hr'.le,mul_sub]
  exact ⟨hi.congr hh,(integral_congr_ae hh).symm.trans (he.symm.trans hf)⟩
end Testing

open Lean in
run_cmd do
  for n in #[``Testing.integral_difference, ``Testing.diagonal_Petz] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Integration of the ALT upper bound after cancellation in the eigenbasis of A. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Testing
open MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B V : Op ι} {p : ι → ℝ} {s r : ℝ}

/-- The q=1 trace case of the published Araki–Lieb–Thirring inequality,
with both sides written using the same spectral calculus. -/
def ALT (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ {X Y : Op ι} {a : ℝ}, X.PosSemidef → Y.PosSemidef → 0 < a → a < 1 →
    (power X a * power Y a).trace.re ≤ (power (CFC.sqrt Y*X*CFC.sqrt Y) a).trace.re

theorem Eig.inverse_shift (h : Eig A V p) (hp : ∀ i, 0 ≤ p i) (hr : 0 < r) :
    Eig (A+(r : ℂ) • (1 : Op ι))⁻¹ V (fun i => (p i+r)⁻¹) := by
  have hj : Eig (A+(r : ℂ) • (1 : Op ι)) V (fun i => p i+r) := by
    simpa only [Complex.ofReal_one,one_smul,Complex.ofReal_neg,neg_smul,sub_neg_eq_add,one_mul]
      using h.affine 1 (-r)
  refine ⟨h.uv,h.vu,Matrix.inv_eq_right_inv ?_⟩
  have hd : lawDiag (fun i => p i+r) * lawDiag (fun i => (p i+r)⁻¹) = (1 : Op ι) := by
    rw [lawDiag,lawDiag,diagonal_mul_diagonal]
    ext i j
    have hi : 0 < p i+r := add_pos_of_nonneg_of_pos (hp i) hr
    by_cases he : i=j
    · subst j
      simp [show (p i:ℂ)+r ≠ 0 by exact_mod_cast hi.ne']
    simp [he]
  rw [hj.rep,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ V,h.vu,mul_one,
    Matrix.mul_assoc V (lawDiag _),hd,mul_one,h.uv]

theorem diag_weight (V B : Op ι) (p : ι → ℝ) :
    (V*lawDiag p*Vᴴ*B).trace.re = ∑ i, p i*((Vᴴ*B*V) i i).re := by
  rw [lift_score]
  simp [trace,lawDiag,Complex.re_sum,diagonal_mul]

theorem weight_sum (h : V*Vᴴ=1) (B : Op ι) :
    (∑ i, ((Vᴴ*B*V) i i).re) = B.trace.re := by
  rw [← Complex.re_sum]
  change (Vᴴ*B*V).trace.re=_
  rw [trace_mul_cycle,h,one_mul]

theorem ht_ceiling (alt : ALT ι) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : 0 < s) (hu : s < 1) : HT A B s ≤ Petz A B s := by
  let V : Op ι := ha.isHermitian.eigenvectorUnitary
  let p := ha.isHermitian.eigenvalues
  let W := power B (1-s)
  let w := fun i => ((Vᴴ*W*V) i i).re
  have h : Eig A V p := eig ha.isHermitian
  have hp : ∀ i, 0 ≤ p i := ha.eigenvalues_nonneg
  let f := fun i r => difference (p i) s r * w i
  have hi (i) : Integrable (f i) ray := (integral_difference (hp i) hs hu).1.mul_const _
  have he : Petz A B s = ∫ r, ∑ i, f i r ∂ray := by
    rw [Petz,h.power_eq ha,diag_weight,integral_finsetSum _ (fun i _ => hi i)]
    apply sum_congr rfl
    intro i _
    unfold f
    rw [integral_mul_const,(integral_difference (hp i) hs hu).2]
  obtain ⟨hi',he'⟩ := shift_identity ha hb hs hu
  rw [he',he]
  apply integral_mono_ae hi' (integrable_finsetSum _ (fun i _ => hi i))
  filter_upwards [ae_ray] with r hr
  have hd : (A+(r : ℂ) • (1 : Op ι)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul (show (0:ℂ) < r by exact_mod_cast hr)).add_posSemidef ha
  have hj := alt hd.inv.posSemidef hb (sub_pos.mpr hu) (by linarith)
  rw [(h.inverse_shift hp hr).power_eq hd.inv.posSemidef,diag_weight] at hj
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hj _) hs.le) (le_of_eq ?_)
  change s*(r^(s-1)*W.trace.re- ∑ i, ((p i+r)⁻¹)^(1-s)*w i) = ∑ i, f i r
  rw [← weight_sum h.uv,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  change s*(r^(s-1)*w i-((p i+r)⁻¹)^(1-s)*w i) = s*(r^(s-1)-(p i+r)^(s-1))*w i
  have hx := add_nonneg (hp i) hr.le
  rw [Real.inv_rpow hx,← Real.rpow_neg hx,show -(1-s)=s-1 by ring]
  ring
end Testing

open Lean in
run_cmd do
  for n in #[``Testing.ht_ceiling] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
