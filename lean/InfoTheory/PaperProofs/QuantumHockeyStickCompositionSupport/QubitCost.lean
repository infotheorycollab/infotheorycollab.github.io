module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitPrivacy

@[expose] public section
/-! Interpolation to endpoints with a pure state or equal purities. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Set
namespace Qubit
variable {X Y : Experiment Bit} {g δ : ℝ}

def mixPair (X Y : Experiment Bit) (a : ℝ) := Experiment.mk (blend X.r Y.r a) (blend X.s Y.s a)

def edge (g δ : ℝ) (X : Experiment Bit) :=
  Admissible X g δ ∧ (detR X.r = detR X.s ∨ detR X.r = 0 ∨ detR X.s = 0)

theorem swap_valid (h : Admissible X g δ) : Admissible X.swap g δ :=
  ⟨h.1.swap,h.2.2,h.2.1⟩

theorem swap_edge (h : edge g δ X) : edge g δ X.swap := by
  refine ⟨swap_valid h.1,?_⟩
  simp only [swap]
  rcases h.2 with hh | hh | hh
  · exact Or.inl hh.symm
  · exact Or.inr (Or.inr hh)
  · exact Or.inr (Or.inl hh)

def Z : Mat := !![1,0;0,-1]

def vary (A : Mat) (x : ℝ) := A+(x : ℂ) • Z

def travel (X : Experiment Bit) (g t : ℝ) :=
  Experiment.mk (vary X.r (g*t)) (vary X.s t)

theorem det_vary (A : Mat) (t : ℝ) :
    detR (vary A t) = detR A + t*((A 1 1).re-(A 0 0).re)-t^2 := by
  simp [vary,detR,det_fin_two,Z]
  ring

theorem travel_fixed (X : Experiment Bit) (g t : ℝ) :
    diff (travel X g t) g = diff X g := by
  simp only [travel,vary,diff,Complex.ofReal_mul]
  module

theorem vary_state {A : Mat} (h : State A) {t : ℝ} (hp : 0 ≤ detR (vary A t)) :
    State (vary A t) := by
  have hz : Z.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hh : (vary A t).IsHermitian := by
    simp [Matrix.IsHermitian,vary,conjTranspose_add,conjTranspose_smul,
      show Aᴴ = A from h.1.isHermitian,show Zᴴ = Z from hz]
  have ht : (vary A t).trace=1 := by
    rw [vary,trace_add,trace_smul,h.2,show Z.trace=0 by simp [Z,trace,Fin.sum_univ_two],
      smul_zero,add_zero]
  exact ⟨psd_of_det hh (by simpa using ht : (vary A t).trace=((1 : ℝ) : ℂ)) zero_le_one hp,ht⟩

theorem ordered_admissible (h : X.Valid) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (hle : detR X.s ≤ detR X.r) (h1 : -loss g δ ≤ detR (diff X g)) :
    Admissible X g δ := by
  refine ⟨h,(private_iff h hg hd).mpr h1,(private_iff h.swap hg hd).mpr ?_⟩
  rw [det_ineq X h] at h1
  rw [det_ineq _ h.swap,swap,trace_mul_comm]
  simp only
  linarith [mul_nonneg (show 0 ≤ g^2-1 by nlinarith) (sub_nonneg.mpr hle)]

theorem travel_endpoint (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (h1 : detR X.s < detR X.r) (h2 : 0 < detR X.s) {b : ℝ} (hb : detR (vary X.s b) < 0) :
    ∃ u, 0 < u ∧ u ≤ 1 ∧ edge g δ (travel X g (u*b)) := by
  let F (u : ℝ) := min (detR (vary X.s (u*b)))
    (detR (vary X.r (g*(u*b)))-detR (vary X.s (u*b)))
  have hf : Continuous F := by
    unfold F
    simp_rw [det_vary]
    fun_prop
  have h0 : 0 < F 0 := by simpa [F,vary] using lt_min h2 (sub_pos.mpr h1)
  have h3 : F 1 ≤ 0 := (min_le_left _ _).trans (by simpa using hb.le)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn ⟨h3,h0.le⟩
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by intro hz;rw [← hz] at he;linarith)
  have h4 := le_min_iff.mp (le_of_eq he.symm)
  have hle := sub_nonneg.mp h4.2
  have hv : (travel X g (u*b)).Valid :=
    ⟨vary_state h.1.1 (h4.1.trans hle),vary_state h.1.2 h4.1⟩
  refine ⟨u,hu0,hu.2,ordered_admissible hv hg hd hle ?_,?_⟩
  · rw [travel_fixed]
    exact (private_iff h.1 hg hd).mp h.2.1
  by_cases hz : detR (vary X.s (u*b)) = 0
  · exact Or.inr (Or.inr hz)
  have hpos := lt_of_le_of_ne h4.1 (Ne.symm hz)
  exact Or.inl (sub_eq_zero.mp (le_antisymm (by
    by_contra! hp
    have hh : 0 < F u := lt_min hpos hp
    linarith) h4.2))

theorem travel_split (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (h1 : detR X.s < detR X.r) (h2 : 0 < detR X.s) :
    ∃ A B r, 0 < r ∧ r < 1 ∧ edge g δ A ∧ edge g δ B ∧ X = mixPair A B r := by
  let d := (X.s 1 1).re-(X.s 0 0).re
  let b := detR X.s + |d| + 1
  have hb : 0 < b := by unfold b; positivity
  have h3 : detR (vary X.s b) < 0 := by
    rw [det_vary]
    change detR X.s + b*d-b^2 < 0
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self d) hb.le,
      show b=detR X.s+|d|+1 from rfl,abs_nonneg d,
      mul_nonneg (show 0 ≤ b-1 by unfold b;linarith [abs_nonneg d]) h2.le]
  have h4 : detR (vary X.s (-b)) < 0 := by
    rw [det_vary]
    change detR X.s + -b*d-(-b)^2 < 0
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs d) hb.le,
      show b=detR X.s+|d|+1 from rfl,abs_nonneg d,
      mul_nonneg (show 0 ≤ b-1 by unfold b;linarith [abs_nonneg d]) h2.le]
  obtain ⟨u,hu,_,hU⟩ := travel_endpoint h hg hd h1 h2 h3
  obtain ⟨v,hv,_,hV⟩ := travel_endpoint h hg hd h1 h2 h4
  let r := v/(u+v)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < u+v)).mpr (by linarith)
  have he : r*(u+v)=v := div_mul_cancel₀ _ (by positivity)
  have he' : (r : ℂ)*((u : ℂ)+v)=v := by exact_mod_cast he
  have hh (A : Mat) (z : ℝ) : A = blend (vary A (z*(u*b))) (vary A (z*(v*(-b)))) r := by
    simp only [blend,vary,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,
      Complex.ofReal_neg]
    calc
      _ = A + ((z : ℂ)*b*((r : ℂ)*(u+v)-v)) • Z := by rw [he',sub_self,mul_zero,zero_smul,add_zero]
      _ = _ := by module
  exact ⟨_,_,r,hr,hr',hU,hV,by
    have hs := hh X.s 1
    rw [one_mul,one_mul] at hs
    exact congrArg₂ Experiment.mk (hh X.r g) hs⟩
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.travel_split, ``Qubit.ordered_admissible] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Pure–mixed interpolation in the active eigenbasis. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X : Experiment Bit} {A B P : Mat} {g d δ : ℝ}

theorem state_effect (ha : State A) : Effect A := by
  have hh : (1-A).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_one,show Aᴴ=A from ha.1.isHermitian]
  have he : (1-A).det=A.det := by
    have h := det_linear (1 : Mat) A 1 (-1)
    norm_num [ha.2,Bit,sub_eq_add_neg] at h
    exact h.trans (by ring)
  refine ⟨ha.1,psd_of_det hh (x := 1) ?_ zero_le_one ?_⟩
  · norm_num [trace_sub,ha.2,Bit]
  · rw [detR,he];exact det_nn ha.1

theorem det_order (ha : State A) (hb : B.PosSemidef) :
    detR A ≤ detR (A+B) := by
  have hh := det_linear A B 1 1
  simp only [one_smul,one_pow,one_mul,ha.2] at hh
  rw [detR,detR,hh,Complex.add_re,Complex.add_re,Complex.sub_re]
  linarith [psd_bound (state_effect ha) hb,show 0 ≤ B.det.re from det_nn hb]

theorem det_strict (h : X.Valid) (hg : 1 ≤ g) (ha : detR X.r = 0) (hb : 0 < detR X.s) :
    detR (diff X.swap g) < 0 := by
  by_contra! hn
  have hh : (-diff X.swap g).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_neg,show (diff X.swap g)ᴴ=diff X.swap g from
      diff_herm h.swap g]
  have hp := psd_of_det hh (x := g-1) (by
    rw [trace_neg,trace_diff h.swap,Complex.ofReal_sub,Complex.ofReal_one]
    ring) (by linarith) (by simpa [detR,det_neg,Bit] using hn)
  have hd := det_order h.2 hp
  rw [diff,swap] at hd
  change detR X.s ≤ detR (X.s + -(X.s - (g : ℂ) • X.r)) at hd
  rw [show X.s + -(X.s - (g : ℂ) • X.r)=(g : ℂ) • X.r by abel,
    detR,detR,det_smul,← det_real h.1.1.isHermitian,ha] at hd
  simp at hd
  exact not_lt.mpr hd hb

def pencil (P : Mat) (g u : ℝ) :=
  ((g-1+2*u : ℝ) : ℂ) • P - ((g-1+u : ℝ) : ℂ) • (1 : Mat)

def line (A P : Mat) (g u : ℝ) := (g : ℂ) • A + pencil P g u

theorem pencil_exists (h : X.Valid) (hg : 1 ≤ g) (hd : 0 < d)
    (he : detR (diff X.swap g) = -loss g d) :
    ∃ P, State P ∧ detR P = 0 ∧ line X.r P g d = X.s := by
  let n := g-1+2*d
  let e := g-1+d
  have hn : 0 < n := by unfold n;linarith
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let D := diff X.swap g
  let P := (n : ℂ)⁻¹ • (D+(e : ℂ) • (1 : Mat))
  have hh : D.IsHermitian := diff_herm h.swap g
  have ht : D.trace = 1-(g : ℂ) := trace_diff h.swap g
  have h1 : P.trace=1 := by
    rw [trace_smul,trace_add,trace_smul,trace_one,ht,smul_eq_mul,smul_eq_mul]
    norm_num [Bit]
    rw [inv_mul_eq_iff_eq_mul₀ hn']
    unfold e n
    push_cast
    ring
  have h2 : detR P=0 := by
    rw [detR,det_smul,det_shift,ht,← det_real hh,he]
    have h3 : ((-loss g d : ℝ) : ℂ)+(e : ℂ)*(1-g)+(e : ℂ)^2=0 := by
      unfold loss e
      push_cast
      ring
    rw [h3,mul_zero,Complex.zero_re]
  have h3 : P.IsHermitian := by
    simp [Matrix.IsHermitian,P,conjTranspose_smul,conjTranspose_add,show Dᴴ=D from hh]
  refine ⟨P,⟨psd_of_det h3 (x := 1) (by simpa using h1) zero_le_one h2.ge,h1⟩,h2,?_⟩
  change (g : ℂ) • X.r + ((n : ℂ) • ((n : ℂ)⁻¹ • (D+(e : ℂ) • 1)) - (e : ℂ) • 1) = X.s
  rw [smul_inv_smul₀ hn',add_sub_cancel_right]
  change (g : ℂ) • X.r + (X.s-(g : ℂ) • X.r)=X.s
  abel

theorem line_trace (ha : State A) (hp : State P) (g u : ℝ) :
    (line A P g u).trace = 1 := by
  norm_num [line,pencil,trace_add,trace_sub,trace_smul,ha.2,hp.2,Bit]
  ring

theorem line_state (ha : State A) (hp : State P) {u : ℝ} (hd : 0 ≤ detR (line A P g u)) :
    State (line A P g u) := by
  have hh : (line A P g u).IsHermitian := by
    simp [line,pencil,Matrix.IsHermitian,conjTranspose_add,conjTranspose_smul,conjTranspose_sub,
      show Aᴴ=A from ha.1.isHermitian,show Pᴴ=P from hp.1.isHermitian]
  exact ⟨psd_of_det hh (x := 1) (by simpa using line_trace ha hp g u) zero_le_one hd,
    line_trace ha hp g u⟩

theorem line_rays (ha : State A) (hp : State P) (ha' : detR A=0) (hp' : detR P=0)
    (hg : 1 ≤ g) {u : ℝ} (hd : detR (line A P g u)=0) :
    Rays ⟨A,line A P g u⟩ (overlap g u) := by
  let Y := Experiment.mk A (line A P g u)
  have hv : Y.Valid := ⟨ha,line_state ha hp hd.ge⟩
  have he : diff Y.swap g = pencil P g u := by
    change (g : ℂ) • A + pencil P g u - (g : ℂ) • A = _
    abel
  have hd' : detR (pencil P g u) = -loss g u := by
    rw [pencil,sub_eq_add_neg,← neg_smul,detR,det_linear,← det_real hp.1.isHermitian,hp',
      hp.2,mul_one,hp.2,det_one,trace_one]
    norm_num [Bit,loss,pow_two]
    ring
  have h1 := det_ineq Y.swap hv.swap g
  rw [he,hd'] at h1
  change _ = detR (line A P g u)+g^2*detR A+g*((line A P g u*A).trace.re-1) at h1
  rw [trace_mul_comm,hd,ha'] at h1
  have hg0 : 0 < g := by linarith
  have h2 : overlap g u = (A*line A P g u).trace.re := by
    unfold overlap
    unfold loss at h1
    field_simp
    linarith
  rw [h2]
  exact pure_rays hv ha' hd
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.pencil_exists, ``Qubit.line_rays] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! The cost in a pure–mixed interpolation is the exact mean of the two pure costs. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X : Experiment Bit} {A P : Mat} {g d δ : ℝ}

theorem line_endpoints (ha : State A) (hp : State P) (ha' : detR A=0) (hp' : detR P=0)
    (hg : 1 ≤ g) :
    detR (line A P g 0) ≤ 0 ∧ detR (line A P g 1) ≤ 0 := by
  have hg0 : (0 : ℂ) ≤ g := by exact_mod_cast (show 0 ≤ g by linarith)
  have hg1 : (0 : ℂ) ≤ (g : ℂ)-1 := by exact_mod_cast sub_nonneg.mpr hg
  constructor
  · by_contra! hn
    have h := det_order (line_state ha hp hn.le) ((state_effect hp).2.smul hg1)
    have he : line A P g 0 + ((g : ℂ)-1) • (1-P) = (g : ℂ) • A := by
      unfold line pencil
      push_cast
      module
    rw [he] at h
    have he' : detR ((g : ℂ) • A) = 0 := by
      rw [detR,det_smul,← det_real ha.1.isHermitian,ha',Complex.ofReal_zero,mul_zero,Complex.zero_re]
    linarith
  · by_contra! hn
    have h := det_order (line_state ha hp hn.le) ((state_effect ha).2.smul hg0)
    have he : line A P g 1 + (g : ℂ) • (1-A) = ((g : ℂ)+1) • P := by
      unfold line pencil
      push_cast
      module
    rw [he] at h
    have he' : detR (((g : ℂ)+1) • P) = 0 := by
      rw [detR,det_smul,← det_real hp.1.isHermitian,hp',Complex.ofReal_zero,mul_zero,Complex.zero_re]
    linarith

theorem pure_mixed (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1)
    (ha : detR X.r = 0) (hb : 0 < detR X.s) :
    ∃ Y Z : Experiment Bit, ∃ x y r : ℝ, 0 ≤ x ∧ x < 1 ∧ 0 < y ∧ y ≤ 1 ∧
      0 < r ∧ r < 1 ∧ r*x+(1-r)*y ≤ δ ∧
      Rays Y (overlap g x) ∧ Rays Z (overlap g y) ∧ X = mixPair Y Z r := by
  have hn := det_strict h.1 hg ha hb
  obtain ⟨d,h1,h2⟩ := loss_root hg (neg_pos.mpr hn)
  have h3 : d ≤ δ := by
    by_contra! h3
    have he := (private_iff h.1.swap hg hd).mp h.2.2
    linarith [loss_strict hg hd h3]
  obtain ⟨P,hp,hp',he⟩ := pencil_exists h.1 hg h1 (by linarith)
  obtain ⟨h4,h5⟩ := line_endpoints h.1.1 hp ha hp' hg
  let F := fun u => detR (line X.r P g u)
  have hf : Continuous F := by
    simp only [F,detR,det_fin_two,line,pencil,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have hd' : 0 < F d := by unfold F; rw [he];exact hb
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc h1.le hf.continuousOn ⟨h4,hd'.le⟩
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' (h3.trans hu.le) hf.continuousOn ⟨h5,hd'.le⟩
  have hxd := lt_of_le_of_ne hx.2 (by intro e;rw [e] at hx';linarith)
  have hdy := lt_of_le_of_ne hy.1 (by intro e;rw [← e] at hy';linarith)
  have hxy := sub_pos.mpr (hxd.trans hdy)
  let r := (y-d)/(y-x)
  have hr : 0 < r := div_pos (sub_pos.mpr hdy) hxy
  have hr' : r < 1 := (div_lt_one hxy).mpr (by linarith)
  have hm : r*x+(1-r)*y=d := by unfold r;field_simp;ring
  refine ⟨_,_,x,y,r,hx.1,hxd.trans_le (h3.trans hu.le),h1.trans hdy,hy.2,
    hr,hr',hm.trans_le h3,line_rays h.1.1 hp ha hp' hg hx',line_rays h.1.1 hp ha hp' hg hy',?_⟩
  have h0 : X.r = blend X.r X.r r := by
    simp only [blend,Complex.ofReal_sub,Complex.ofReal_one]
    module
  have h6 : X.s = blend (line X.r P g x) (line X.r P g y) r := by
    rw [← he,← hm]
    unfold line pencil blend
    push_cast
    module
  exact congrArg₂ Experiment.mk h0 h6
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.pure_mixed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Radial reduction of an equal-purity qubit pair. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {A : Mat} {X : Experiment Bit} {g δ d a b t : ℝ}

def center : Mat := ((1/2 : ℝ) : ℂ) • 1

def radial (X : Experiment Bit) (t : ℝ) :=
  Experiment.mk (blend X.r center t) (blend X.s center t)

theorem center_state : State center := by
  have hp : (0 : ℂ) ≤ ((1/2 : ℝ) : ℂ) := by exact_mod_cast (show (0:ℝ) ≤ 1/2 by norm_num)
  exact ⟨PosSemidef.one.smul hp,by norm_num [center,trace_smul,Bit]⟩

theorem radial_valid (h : X.Valid) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (radial X t).Valid :=
  ⟨blend_state h.1 center_state h0 h1,blend_state h.2 center_state h0 h1⟩

theorem radius_bound (ha : State A) : 4*detR A ≤ 1 := by
  have hh : (A-center).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sub,show Aᴴ=A from ha.1.isHermitian,show centerᴴ=center from
      center_state.1.isHermitian]
  have h := posSemidef_conjTranspose_mul_self (A-center)
  rw [show (A-center)ᴴ=A-center from hh] at h
  have he : ((A-center)*(A-center)).trace.re = 1/2-2*detR A := by
    rw [sub_mul,mul_sub,mul_sub,characteristic,ha.2,one_smul]
    unfold center
    rw [mul_smul_comm,mul_one,smul_mul_assoc,one_mul,mul_smul_comm,smul_mul_assoc,one_mul]
    norm_num [detR,trace_sub,trace_smul,ha.2,Bit]
    ring
  linarith [psd_trace h]

theorem at_center (ha : State A) (he : 1-4*detR A=0) : A=center := by
  have hh : (A-center)ᴴ=A-center := by
    rw [conjTranspose_sub,show Aᴴ=A from ha.1.isHermitian,show centerᴴ=center from
      center_state.1.isHermitian]
  have h := posSemidef_conjTranspose_mul_self (A-center)
  have h0 : ((A-center)ᴴ*(A-center)).trace.re=0 := by
    rw [hh,sub_mul,mul_sub,mul_sub,characteristic,ha.2,one_smul]
    unfold center
    rw [mul_smul_comm,mul_one,smul_mul_assoc,one_mul,mul_smul_comm,smul_mul_assoc,one_mul]
    norm_num [detR,trace_sub,trace_smul,ha.2,Bit] at he ⊢
    linarith
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp (tr_zero h h0))

theorem radial_state (ha : State A) (ht : 0 < t) (he : t^2=1-4*detR A) :
    ∃ P : Mat, State P ∧ detR P=0 ∧ A=blend P center t := by
  let P : Mat := (t : ℂ)⁻¹ • (A - ((1-t : ℝ) : ℂ) • center)
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hh : P.IsHermitian := by
    simp [Matrix.IsHermitian,P,conjTranspose_smul,conjTranspose_sub,
      show Aᴴ=A from ha.1.isHermitian,show centerᴴ=center from center_state.1.isHermitian]
  have h1 : P.trace = 1 := by
    rw [trace_smul,trace_sub,trace_smul,ha.2,center_state.2,smul_eq_mul,smul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_one,mul_one,sub_sub_cancel,inv_mul_cancel₀ ht']
  have h2 : detR P = 0 := by
    have hd : (A-((1-t : ℝ) : ℂ) • center).det=0 := by
      rw [center,smul_smul,sub_eq_add_neg,← neg_smul,det_shift,ha.2,← det_real ha.1.isHermitian]
      exact_mod_cast (show detR A + -((1-t)*(1/2))*1+(-((1-t)*(1/2)))^2=0 by nlinarith)
    rw [detR,det_smul,hd,mul_zero,Complex.zero_re]
  refine ⟨P,⟨psd_of_det hh (x := 1) (by simpa using h1) zero_le_one h2.ge,h1⟩,h2,?_⟩
  unfold blend P
  rw [smul_inv_smul₀ ht',sub_add_cancel]

theorem equal_purity (h : X.Valid) (he : detR X.r=detR X.s) :
    X.r=X.s ∨ ∃ Y t, 0 < t ∧ t ≤ 1 ∧ Y.Valid ∧ detR Y.r=0 ∧ detR Y.s=0 ∧ X=radial Y t := by
  let t := Real.sqrt (1-4*detR X.r)
  have ht : t^2 = 1-4*detR X.r := Real.sq_sqrt (sub_nonneg.mpr (radius_bound h.1))
  by_cases h0 : t=0
  · left
    rw [at_center h.1 (by nlinarith),at_center h.2 (by nlinarith)]
  have hp := lt_of_le_of_ne (show 0 ≤ t from Real.sqrt_nonneg _) (Ne.symm h0)
  obtain ⟨P,hp',hP,hr⟩ := radial_state h.1 hp ht
  obtain ⟨Q,hq',hQ,hs⟩ := radial_state h.2 hp (ht.trans (by rw [he]))
  exact Or.inr ⟨⟨P,Q⟩,t,hp,by nlinarith [det_nn h.1.1],⟨hp',hq'⟩,hP,hQ,
    congrArg₂ Experiment.mk hr hs⟩
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.equal_purity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact privacy cost along a common depolarization of two pure states. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X : Experiment Bit} {g t d δ : ℝ}

def rawCost (g t d : ℝ) := t*d - (1-t)*(g-1)/2

theorem trivially_private (h : X.Valid) (hg : 1 ≤ g) : Private X.r X.s g 1 := by
  intro T ht
  change (T*diff X g).trace.re ≤ 1
  rw [diff_value]
  exact (sub_le_self _ (mul_nonneg (zero_le_one.trans hg) (test_bounds ht h.2).1)).trans
    (test_bounds ht h.1).2

theorem full_budget (h : X.Valid) (hg : 1 ≤ g) : Admissible X g 1 :=
  ⟨h,trivially_private h hg,trivially_private (X:=X.swap) h.swap hg⟩

theorem radial_det (h : X.Valid) (hr : detR X.r=0) (hs : detR X.s=0)
    (r : Rays X (overlap g d)) (hg : 1 ≤ g) (t : ℝ) :
    detR (diff (radial X t) g) = -loss g (rawCost g t d) := by
  have hg0 : 0 < g := by linarith
  have he : detR (diff X g) = -loss g d := by
    rw [det_ineq X h,hr,hs,r.tr,Complex.ofReal_re,overlap,loss]
    field_simp
    ring
  let c := (1-t)*(1-g)/2
  have he' : diff (radial X t) g = (t : ℂ) • diff X g + (c : ℂ) • (1 : Mat) := by
    unfold radial c
    simp only [diff,blend,center,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    module
  rw [he',detR,det_shift,trace_smul,trace_diff h g,det_smul,← det_real (diff_herm h g),he]
  norm_num [Bit,smul_eq_mul,pow_two,loss,c,rawCost]
  ring

theorem radial_zero (h : X.Valid) (hr : detR X.r=0) (hs : detR X.s=0)
    (r : Rays X (overlap g d)) (hg : 1 ≤ g) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hd : 0 ≤ d) (hc : rawCost g t d ≤ 0) : Admissible (radial X t) g 0 := by
  have he := radial_valid h h0 h1
  have hx : loss g (rawCost g t d) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg hc
    unfold rawCost
    nlinarith [mul_nonneg h0 hd,mul_nonneg h0 (sub_nonneg.mpr hg)]
  refine ⟨he,(private_iff he hg le_rfl).mpr ?_,(private_iff he.swap hg le_rfl).mpr ?_⟩
  · rw [radial_det h hr hs r hg t]
    simpa [loss] using hx
  · change _ ≤ detR (diff (radial X.swap t) g)
    rw [radial_det h.swap hs hr r.flip hg t]
    simpa [loss] using hx

theorem cost_le (h : X.Valid) (hr : detR X.r=0) (hs : detR X.s=0)
    (r : Rays X (overlap g d)) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (hv : Admissible (radial X t) g δ) : rawCost g t d ≤ δ := by
  have he := (private_iff hv.1 hg hd).mp hv.2.1
  rw [radial_det h hr hs r hg t] at he
  by_contra! hu
  linarith [loss_strict hg hd hu]

theorem radial_split (h : X.Valid) (hr : detR X.r=0) (hs : detR X.s=0)
    (r : Rays X (overlap g d)) (hg : 1 ≤ g) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hd : 0 ≤ d) (hc : 0 < rawCost g t d) :
    ∃ Y a, Admissible Y g 0 ∧ 0 < a ∧ a ≤ 1 ∧ a*d = rawCost g t d ∧
      radial X t = mixPair X Y a := by
  have hd0 : 0 < d := by
    unfold rawCost at hc
    by_contra! hu
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hu,
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hg)]
  let b := (g-1)/(2*d+g-1)
  let a := rawCost g t d / d
  have hb : 0 < 2*d+g-1 := by linarith
  have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hg) hb.le
  have hb1 : b ≤ 1 := (div_le_one hb).mpr (by linarith)
  have hzero : rawCost g b d ≤ 0 := by
    apply le_of_eq
    unfold b rawCost
    field_simp
    ring
  have ha : a ≤ 1 := by
    unfold a
    rw [div_le_one hd0]
    unfold rawCost
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hg)]
  refine ⟨_,a,radial_zero h hr hs r hg hb0 hb1 hd hzero,div_pos hc hd0,ha,
    div_mul_cancel₀ _ hd0.ne',?_⟩
  have he : a+(1-a)*b=t := by
    have hbb : b*(2*d+g-1)=g-1 := div_mul_cancel₀ _ hb.ne'
    unfold a rawCost
    field_simp
    linear_combination (1-t)*hbb
  have hh (A : Mat) : blend A center t = blend A (blend A center b) a := by
    rw [← he]
    unfold blend
    push_cast
    module
  exact congrArg₂ Experiment.mk (hh X.r) (hh X.s)
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.radial_zero, ``Qubit.radial_split, ``Qubit.cost_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
