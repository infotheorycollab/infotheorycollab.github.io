module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Dimension
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
/-! Positive and negative projections of a Hermitian matrix with at most two nonzero eigenvalues. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {D P Q : Op ι} {d e : ℝ}

def signProjection (D : Op ι) (d e : ℝ) :=
  ((d : ℂ)*((d : ℂ)+(e : ℂ)))⁻¹ • (D*D+(e : ℂ) • D)

theorem signProjection_effect (hh : D.IsHermitian) (hd : 0 < d) (he : 0 < e)
    (h : D*(D*D+(e : ℂ) • D) = (d : ℂ) • (D*D+(e : ℂ) • D)) :
    let P := signProjection D d e
    Effect P ∧ P*P=P ∧ D*P=(d : ℂ) • P ∧ P*D=(d : ℂ) • P := by
  intro P
  have hn : (d : ℂ)*((d : ℂ)+(e : ℂ)) ≠ 0 := by
    exact_mod_cast (show d*(d+e) ≠ 0 by positivity)
  have hp : Pᴴ = P := by
    simp [P,signProjection,conjTranspose_add,conjTranspose_mul,conjTranspose_smul,
      show Dᴴ = D from hh]
  have hl : D*P=(d : ℂ) • P := by
    unfold P signProjection
    rw [mul_smul_comm,h,smul_comm]
  have hr : P*D=(d : ℂ) • P := by
    simpa [conjTranspose_mul,conjTranspose_smul,hp,show Dᴴ = D from hh] using
      congrArg conjTranspose hl
  have hpp : P*P=P := by
    calc
      P*P = ((d : ℂ)*((d : ℂ)+(e : ℂ)))⁻¹ • ((D*D+(e : ℂ) • D)*P) := by
        rw [← smul_mul_assoc];rfl
      _ = _ := by
        rw [add_mul,Matrix.mul_assoc,smul_mul_assoc,hl,mul_smul_comm,hl,
          show (d : ℂ) • (d : ℂ) • P + (e : ℂ) • (d : ℂ) • P =
            ((d : ℂ)*((d : ℂ)+(e : ℂ))) • P by module,inv_smul_smul₀ hn]
  exact ⟨projection_effect hp hpp,hpp,hl,hr⟩

theorem cubic_optimum (hh : D.IsHermitian) (hd : 0 < d) (he : 0 < e)
    (h : D*(D*D) = ((d : ℂ)-(e : ℂ)) • (D*D) + ((d : ℂ)*e) • D)
    (ht : D.trace = (d : ℂ)-e) (hu : (D*D).trace = (d : ℂ)^2+(e : ℂ)^2) :
    Optimum D d := by
  have h1 := signProjection_effect hh hd he (by rw [mul_add,mul_smul_comm,h];module)
  have hn : (-D).IsHermitian := by rw [Matrix.IsHermitian,conjTranspose_neg,show Dᴴ = D from hh]
  have h2 := signProjection_effect hn he hd (by
    simp only [mul_add,neg_mul,mul_neg,neg_neg,mul_smul_comm,h]
    module)
  let P := signProjection D d e
  let Q := signProjection (-D) e d
  have hd' : (0 : ℂ) ≤ d := by exact_mod_cast hd.le
  have he' : (0 : ℂ) ≤ e := by exact_mod_cast he.le
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hde : (d : ℂ)+e ≠ 0 := by exact_mod_cast (show d+e ≠ 0 by positivity)
  have hp : (d : ℂ) • P = ((d : ℂ)+e)⁻¹ • (D*D+(e : ℂ) • D) := by
    unfold P signProjection
    rw [smul_smul,mul_inv,← mul_assoc,mul_inv_cancel₀ hd0,one_mul]
  have hq : (e : ℂ) • Q = ((d : ℂ)+e)⁻¹ • (D*D-(d : ℂ) • D) := by
    unfold Q signProjection
    rw [smul_smul,mul_inv,← mul_assoc,mul_inv_cancel₀ he0,one_mul,add_comm (e : ℂ),
      neg_mul,mul_neg,neg_neg,smul_neg,← sub_eq_add_neg]
  have hs : D = (d : ℂ) • P - (e : ℂ) • Q := by
    rw [hp,hq,← smul_sub,show D*D + (e : ℂ) • D - (D*D-(d : ℂ) • D) =
      ((d : ℂ)+e) • D by module,inv_smul_smul₀ hde]
  have hpx : P*((d : ℂ) • P) = (d : ℂ) • P := by rw [mul_smul_comm,h1.2.1]
  have hpq : P*((e : ℂ) • Q) = 0 := by
    have hpd : P*D = (d : ℂ) • P := h1.2.2.2
    rw [hs,mul_sub,hpx,sub_eq_self] at hpd
    exact hpd
  have hv : ((d : ℂ) • P).trace = (d : ℂ) := by
    rw [hp,trace_smul,trace_add,trace_smul,ht,hu,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  have ho := jordan_optimum hs (h1.1.1.smul hd') (h2.1.1.smul he') h1.1 hpx hpq
  rwa [hv,Complex.ofReal_re] at ho

open Lean in
run_cmd do
  for n in #[``signProjection_effect, ``cubic_optimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Tensorization of pure pairs through their squared overlaps. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X : Experiment ι} {Y : Experiment κ} {g d h t u : ℝ}

structure Rays (X : Experiment ι) (h : ℝ) : Prop where
  valid : X.Valid
  rr : X.r*X.r=X.r
  ss : X.s*X.s=X.s
  tr : (X.r*X.s).trace = (h : ℂ)
  rsr : X.r*X.s*X.r=(h : ℂ) • X.r
  srs : X.s*X.r*X.s=(h : ℂ) • X.s

omit [DecidableEq ι] in
theorem Rays.flip (r : Rays X h) : Rays X.swap h :=
  ⟨r.valid.swap,r.ss,r.rr,(trace_mul_comm _ _).trans r.tr,r.srs,r.rsr⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem Rays.times (r : Rays X h) (s : Rays Y t) : Rays (X.times Y) (h*t) := by
  refine ⟨r.valid.times s.valid,?_,?_,?_,?_,?_⟩ <;>
    simp only [Experiment.times,← mul_kronecker_mul,r.rr,s.rr,r.ss,s.ss,r.rsr,s.rsr,r.srs,s.srs,
      trace_kronecker,r.tr,s.tr,Complex.ofReal_mul,kronecker_smul,smul_kronecker,smul_smul]
  all_goals rw [mul_comm (t : ℂ)]

theorem Rays.bounds (r : Rays X h) : 0 ≤ h ∧ h ≤ 1 := by
  have hp := projection_effect r.valid.1.1.isHermitian r.rr
  simpa [r.tr] using test_bounds hp r.valid.2

omit [DecidableEq ι] in
theorem Rays.square (r : Rays X h) (g : ℝ) :
    diff X g * diff X g =
      X.r - (g : ℂ) • (X.r*X.s) - (g : ℂ) • (X.s*X.r) + (g : ℂ)^2 • X.s := by
  unfold diff
  rw [sub_mul,mul_sub,mul_sub,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,r.rr,r.ss]
  module

omit [DecidableEq ι] in
theorem Rays.cubic (r : Rays X h) (g : ℝ) :
    diff X g * (diff X g * diff X g) = (1-(g : ℂ)) • (diff X g * diff X g) +
      ((g : ℂ)*(1-h)) • diff X g := by
  have h1 : X.r * (diff X g * diff X g) = X.r - (g : ℂ) • (X.r*X.s) -
      (g : ℂ) • ((h : ℂ) • X.r) + (g : ℂ)^2 • (X.r*X.s) := by
    rw [r.square,mul_add,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,mul_smul_comm,
      ← Matrix.mul_assoc,← Matrix.mul_assoc X.r X.s,r.rr,r.rsr]
  have h2 : X.s * (diff X g * diff X g) = X.s*X.r - (g : ℂ) • ((h : ℂ) • X.s) -
      (g : ℂ) • (X.s*X.r) + (g : ℂ)^2 • X.s := by
    rw [r.square,mul_add,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,mul_smul_comm,
      ← Matrix.mul_assoc,← Matrix.mul_assoc X.s X.s,r.ss,r.srs]
  calc
    _ = X.r*(diff X g * diff X g) - (g : ℂ) • (X.s*(diff X g * diff X g)) := by
      unfold diff
      rw [sub_mul,smul_mul_assoc]
    _ = _ := by rw [h1,h2,r.square,diff];module

omit [DecidableEq ι] in
theorem Rays.tr_square (r : Rays X h) (g : ℝ) :
    (diff X g*diff X g).trace = 1-2*(g : ℂ)*h+(g : ℂ)^2 := by
  rw [r.square,trace_add,trace_sub,trace_sub,trace_smul,trace_smul,trace_smul,r.tr,
    trace_mul_comm X.s X.r,r.tr,r.valid.1.2,r.valid.2.2]
  simp only [smul_eq_mul]
  ring

def overlap (g d : ℝ) := (1-d)*(1+d/g)

theorem Rays.exact_score (r : Rays X h) (hg : 1 ≤ g) (hd : 0 ≤ d) (he : h = overlap g d) :
    X.Score 1 g d := by
  have hg0 : 0 < g := by linarith
  have eq : (g : ℂ)*(1-h) = (d : ℂ)*((g : ℂ)-1+d) := by
    suffices g*(1-h) = d*(g-1+d) by exact_mod_cast this
    rw [he,overlap];field_simp;ring
  have hherm := diff_herm r.valid g
  simp only [Score,H,Complex.ofReal_one,one_smul]
  by_cases h0 : d=0
  · subst d
    simp [overlap] at he
    have ht : (diff X 1 * diff X 1).trace.re = 0 := by norm_num [r.tr_square,he]
    have hsa : (diff X 1)ᴴ = diff X 1 := diff_herm r.valid 1
    have hz := posSemidef_conjTranspose_mul_self (diff X 1)
    rw [hsa] at hz
    have h₁ := tr_zero hz ht
    have h₂ := (Matrix.conjTranspose_mul_self_eq_zero.mp (by rw [hsa,h₁] : (diff X 1)ᴴ * diff X 1=0))
    simp [diff] at h₂
    rw [sub_eq_zero.mp h₂,show X.s-(g : ℂ) • X.s = -(((g-1 : ℝ) : ℂ) • X.s) by
      rw [Complex.ofReal_sub,Complex.ofReal_one];module]
    exact neg_optimum (r.valid.2.1.smul
      (show (0 : ℂ) ≤ ((g-1 : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr hg))
  have hd0 := lt_of_le_of_ne hd (Ne.symm h0)
  apply cubic_optimum hherm hd0 (show 0 < g-1+d by linarith)
  · rw [r.cubic,eq,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    module
  · rw [diff,trace_sub,trace_smul,r.valid.1.2,r.valid.2.2,smul_eq_mul,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  · rw [r.tr_square,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    linear_combination 2*eq

open Lean in
run_cmd do
  for n in #[``Rays.times, ``Rays.exact_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Two-by-two characteristic identities, state positivity and pure-state overlaps. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
abbrev Mat := Op Bit
variable {A B : Mat} {X : Experiment Bit}

def detR (A : Mat) := A.det.re

theorem det_real (hh : A.IsHermitian) : (detR A : ℂ) = A.det := by
  have h : star A.det = A.det := by rw [← det_conjTranspose,show Aᴴ = A from hh]
  have h' := congrArg Complex.im h
  simp only [Complex.star_def,Complex.conj_im] at h'
  exact Complex.ext rfl (by simp only [Complex.ofReal_im];linarith)

theorem det_nn (ha : A.PosSemidef) : 0 ≤ detR A :=
  (Complex.le_def.mp ha.det_nonneg).1

theorem characteristic (A : Mat) : A*A = A.trace • A - A.det • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,trace,det_fin_two,Fin.sum_univ_two] <;> ring

theorem polar (A B : Mat) :
    A*B+B*A = A.trace • B + B.trace • A +
      ((A*B).trace-A.trace*B.trace) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,trace,Fin.sum_univ_two] <;> ring

theorem det_linear (A B : Mat) (u v : ℂ) :
    (u • A + v • B).det =
    u^2*A.det + v^2*B.det + u*v*(A.trace*B.trace-(A*B).trace) := by
  simp [det_fin_two,trace,Fin.sum_univ_two,Matrix.mul_apply]
  ring

theorem det_shift (A : Mat) (c : ℂ) : (A+c • (1 : Mat)).det = A.det+c*A.trace+c^2 := by
  simp [det_fin_two,trace,Fin.sum_univ_two]
  ring

theorem det_ineq (X : Experiment Bit) (hv : X.Valid) (g : ℝ) :
    detR (diff X g) = detR X.r + g^2 * detR X.s + g*((X.r*X.s).trace.re-1) := by
  have he : diff X g = (1 : ℂ) • X.r + (-(g : ℂ)) • X.s := by
    rw [one_smul,neg_smul,← sub_eq_add_neg];rfl
  unfold detR
  rw [he,det_linear,hv.1.2,hv.2.2]
  simp [pow_two]
  ring

theorem psd_of_det (hh : A.IsHermitian) {x : ℝ} (ht : A.trace = (x : ℂ))
    (hx : 0 ≤ x) (hd : 0 ≤ detR A) : A.PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self A
  rw [show Aᴴ = A from hh] at h
  have hc : (0 : ℂ) ≤ A.det := by rw [← det_real hh]; exact_mod_cast hd
  have hp := h.add ((PosSemidef.one (n := Bit)).smul hc)
  by_cases h0 : x=0
  · have hz : (A*A).trace.re = 0 := by
      have h1 := psd_trace h
      rw [characteristic,ht,h0,Complex.ofReal_zero,zero_smul,zero_sub,trace_neg,
        trace_smul,trace_one] at h1 ⊢
      norm_num [Bit,detR] at hd h1 ⊢
      linarith
    have he : Aᴴ*A = 0 := by rw [show Aᴴ = A from hh,tr_zero h hz]
    rw [Matrix.conjTranspose_mul_self_eq_zero.mp he]
    exact PosSemidef.zero
  rw [characteristic,sub_add_cancel,ht] at hp
  have hx' : (0 : ℂ) ≤ x := by exact_mod_cast hx
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast h0
  simpa only [inv_smul_smul₀ hn] using hp.smul (inv_nonneg.mpr hx')

theorem pure_idem (ha : State A) (hd : detR A = 0) : A*A=A := by
  rw [characteristic,ha.2,← det_real ha.1.isHermitian,hd,Complex.ofReal_zero,zero_smul,
    one_smul,sub_zero]

theorem pure_sandwich (ha : State A) (hd : detR A = 0) (B : Mat) :
    A*B*A=(A*B).trace • A := by
  have he := congrArg (fun M : Mat => M*A) (polar A B)
  rw [add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,ha.2,one_smul,
    one_mul,one_mul,Matrix.mul_assoc B A A,pure_idem ha hd] at he
  have h1 : A*B*A + B*A = (A*B).trace • A + B*A := by
    rw [he]
    module
  exact add_right_cancel h1

theorem pure_rays (hv : X.Valid) (hr : detR X.r=0) (hs : detR X.s=0) :
    Rays X (X.r*X.s).trace.re := by
  have he : ((X.r*X.s).trace.re : ℂ) = (X.r*X.s).trace := by
    have hstar : star (X.r*X.s).trace = (X.r*X.s).trace := by
      rw [← trace_conjTranspose,conjTranspose_mul,show X.rᴴ = X.r from hv.1.1.isHermitian,
        show X.sᴴ = X.s from hv.2.1.isHermitian,trace_mul_comm]
    have h' := congrArg Complex.im hstar
    simp only [Complex.star_def,Complex.conj_im] at h'
    exact Complex.ext rfl (by simp only [Complex.ofReal_im];linarith)
  exact ⟨hv,pure_idem hv.1 hr,pure_idem hv.2 hs,he.symm,
    by rw [pure_sandwich hv.1 hr,he],by rw [pure_sandwich hv.2 hs,trace_mul_comm,he]⟩
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.psd_of_det, ``Qubit.pure_rays, ``Qubit.det_ineq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact determinant criterion for qubit privacy. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X : Experiment Bit} {g δ d : ℝ}

def loss (g d : ℝ) := d*(g-1+d)

theorem loss_strict (hg : 1 ≤ g) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    loss g x < loss g y := by
  unfold loss
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h.le)]

theorem loss_root (hg : 1 ≤ g) {u : ℝ} (hu : 0 < u) :
    ∃ d, 0 < d ∧ loss g d = u := by
  let d := (Real.sqrt ((g-1)^2+4*u)-(g-1))/2
  have h0 := Real.sq_sqrt (by positivity : 0 ≤ (g-1)^2+4*u)
  have hn := Real.sqrt_nonneg ((g-1)^2+4*u)
  exact ⟨d,by unfold d;nlinarith,by unfold loss d;nlinarith⟩

theorem trace_diff (hv : X.Valid) (g : ℝ) : (diff X g).trace = 1-(g : ℂ) := by
  simp [diff,trace_sub,trace_smul,hv.1.2,hv.2.2]

theorem negative_det_score (hv : X.Valid) (hg : 1 ≤ g) (hd : 0 < d)
    (he : detR (diff X g) = -loss g d) : Optimum (diff X g) d := by
  have hh := diff_herm hv g
  have hc := characteristic (diff X g)
  rw [trace_diff hv,← det_real hh,he,loss,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one] at hc
  apply cubic_optimum hh hd (show 0 < g-1+d by linarith)
  · rw [hc,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one]
    rw [hc]
    module
  · rw [trace_diff hv,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  · rw [hc,trace_sub,trace_smul,trace_smul,trace_diff hv,trace_one,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one]
    simp only [smul_eq_mul,Bit,Fintype.card_fin,Nat.cast_ofNat]
    ring

theorem private_iff (hv : X.Valid) (hg : 1 ≤ g) (hd : 0 ≤ δ) :
    Private X.r X.s g δ ↔ -loss g δ ≤ detR (diff X g) := by
  rcases le_or_gt 0 (detR (diff X g)) with hn|hn
  · have h : (-diff X g).PosSemidef := by
      apply psd_of_det (by rw [Matrix.IsHermitian,conjTranspose_neg,
        show (diff X g)ᴴ = diff X g from diff_herm hv g]) (x := g-1)
      · rw [trace_neg,trace_diff hv,Complex.ofReal_sub,Complex.ofReal_one]
        ring
      · linarith
      · simpa [detR,det_neg,Bit] using hn
    have hh := neg_optimum h
    rw [neg_neg] at hh
    have h0 : 0 ≤ loss g δ := mul_nonneg hd (by linarith)
    exact iff_of_true (fun T ht => (hh.1 T ht).trans hd) (by linarith)
  obtain ⟨d,h1,h2⟩ := loss_root hg (neg_pos.mpr hn)
  have ho := negative_det_score hv hg h1 (by linarith)
  constructor
  · intro h
    obtain ⟨T,ht,hv⟩ := ho.2
    have h3 : d ≤ δ := hv.symm.trans_le (h T ht)
    rcases h3.eq_or_lt with h3|h3
    · rw [← h3];linarith
    linarith [loss_strict hg h1.le h3]
  · intro h T ht
    apply (ho.1 T ht).trans
    by_contra! hu
    linarith [loss_strict hg hd hu]

theorem pure_cost (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (hr : detR X.r = 0) (hs : detR X.s = 0) :
    ∃ d, 0 ≤ d ∧ d ≤ δ ∧ Rays X (overlap g d) := by
  have h1 := pure_rays h.1 hr hs
  have h2 := (private_iff h.1 hg hd).mp h.2.1
  rw [det_ineq X h.1,hr,hs] at h2
  have hg0 : 0 < g := by linarith
  rcases h1.bounds.2.eq_or_lt with he|he
  · refine ⟨0,le_rfl,hd,?_⟩
    simpa [he,overlap] using h1
  obtain ⟨d,h3,h4⟩ := loss_root hg (mul_pos hg0 (sub_pos.mpr he))
  refine ⟨d,h3.le,?_,?_⟩
  · by_contra! hu
    linarith [loss_strict hg hd hu]
  have hh : overlap g d = (X.r*X.s).trace.re := by
    unfold loss at h4
    unfold overlap
    field_simp
    linarith
  rw [hh]
  exact h1
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.private_iff, ``Qubit.pure_cost] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
