module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitIteration

@[expose] public section
/-! Strictness from a positive-weight pure branch on each side. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X Y Z : Experiment Bit} {g x y a b : ℝ} {i j : Bool}

def pairLimit (g x y : ℝ) := 1-2*(1-x)*(1-y)/(g+1)

def Control (g : ℝ) (X Y : Experiment Bit) (x y : ℝ) (i j : Bool) :=
  ∃ z, Cap (X.times Y) 1 1 z ∧ z ≤ pairLimit g x y ∧
    (i=true → j=true → z < pairLimit g x y)

theorem Control.comm (h : Control g X Y x y i j) : Control g Y X y x j i := by
  obtain ⟨z,hz,hu,hs⟩ := h
  have he : pairLimit g y x = pairLimit g x y := by unfold pairLimit;ring
  exact ⟨z,hz.comm,hu.trans_eq he.symm,fun hj hi => (hs hi hj).trans_eq he.symm⟩

theorem Control.mix {z : ℝ} {k l : Bool}
    (h : Control g X Z x z i k) (h' : Control g Y Z y z j k)
    (ha : 0 < a) (hu : a ≤ 1) (hl : l=true → i=true ∨ (a<1 ∧ j=true)) :
    Control g (mixPair X Y a) Z (a*x+(1-a)*y) z l k := by
  obtain ⟨v,hv,h1,h2⟩ := h
  obtain ⟨w,hw,h3,h4⟩ := h'
  have he : pairLimit g (a*x+(1-a)*y) z =
      a*pairLimit g x z+(1-a)*pairLimit g y z := by unfold pairLimit;ring
  refine ⟨_,hv.mix hw ha hu,?_,?_⟩
  · rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha.le)
      (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hu))
  intro hL hK
  rw [he]
  rcases hl hL with hi|⟨ht,hj⟩
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h2 hi hK) ha)
      (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hu))
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1 ha.le)
    (mul_lt_mul_of_pos_left (h4 hj hK) (sub_pos.mpr ht))

theorem Mixture.admit (h : Mixture g X x i) (hg : 1 ≤ g) : Admissible X g x := by
  induction h with
  | rr h => exact h
  | pair h₁ h₂ r => exact rays_admit r hg h₁ le_rfl
  | @blend X Y x y a i j k _ _ ha hu _ h1 h2 =>
    have hp {A B C D : Mat} (h3 : Private A B g x) (h4 : Private C D g y) :
        Private (QuantumHockeyStickComposition.blend A C a) (QuantumHockeyStickComposition.blend B D a) g (a*x+(1-a)*y) := by
      intro T ht
      have he : QuantumHockeyStickComposition.blend A C a - (g : ℂ) • QuantumHockeyStickComposition.blend B D a =
          QuantumHockeyStickComposition.blend (A-(g : ℂ) • B) (C-(g : ℂ) • D) a := by unfold QuantumHockeyStickComposition.blend;module
      rw [he,blend_test]
      exact add_le_add (mul_le_mul_of_nonneg_left (h3 _ ht) ha.le)
        (mul_le_mul_of_nonneg_left (h4 _ ht) (sub_nonneg.mpr hu))
    exact ⟨⟨blend_state h1.1.1 h2.1.1 ha.le hu,blend_state h1.1.2 h2.1.2 ha.le hu⟩,
      hp h1.2.1 h2.2.1,hp h1.2.2 h2.2.2⟩

theorem Control.rr (hg : 1 < g) (h : Admissible X g 0) (jY : Admissible Y g y)
    (hy : 0 ≤ y) (hu : y ≤ 1) : Control g X Y 0 y false j := by
  obtain ⟨hh,hl,_⟩ := prob hg.le
  have h1 : Cap Y (1*high g) (1*low g) (curve g y (1*high g) (1*low g)) :=
    fun _ ht => weighted_upper jY hg.le hy hu (by positivity) (by positivity) ht
  have h2 : Cap Y (1*low g) (1*high g) (curve g y (1*low g) (1*high g)) :=
    fun _ ht => weighted_upper jY hg.le hy hu (by positivity) (by positivity) ht
  refine ⟨_,h1.rr h2 jY.1 h hg.le,?_,by simp⟩
  have hg0 : 0 < g := by linarith
  have hle : low g ≤ high g := div_le_div_of_nonneg_right hg.le (by positivity)
  have hh' := mul_self_le_mul_self hl hle
  simp only [curve,responseCurve,one_mul,mul_comm (low g) (high g),sub_self,max_self,
    max_eq_left (sub_nonneg.mpr hh'),max_eq_right (sub_nonpos.mpr hh')]
  apply le_of_eq
  unfold pairLimit high low
  field_simp
  ring

theorem pure_control (hg : 1 < g) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (r : Rays X (overlap g x)) (s : Rays Y (overlap g y)) :
    Control g X Y x y (decide (x<1)) (decide (y<1)) := by
  have h0 : 0 ≤ unionCost x y := by
    unfold unionCost
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') hy]
  have h1 : unionCost x y ≤ 1 := sub_le_self _
    (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))
  have h2 := overlap_merge hg.le hg.le hy hy' hx hx' (le_refl (overlap g y))
  rw [max_self,show unionCost y x = unionCost x y by unfold unionCost;ring] at h2
  obtain ⟨U,_,_,_,_,_,_,_,ho⟩ := jordan (herm_H (r.valid.times s.valid) 1 1)
  obtain ⟨T,ht,he⟩ := ho.2
  have h3 : 1-2*(1-unionCost x y)/(g+1)=pairLimit g x y := by unfold unionCost pairLimit;ring
  rcases h1.eq_or_lt with hu|hu
  · refine ⟨_,ho.1,?_,?_⟩
    · rw [← h3,hu]
      have hb := weighted_upper (rays_admit (r.times s) hg.le h0 h2) hg.le h0 h1
        zero_le_one zero_le_one ht
      rw [hu,curve] at hb
      simpa [pairing,he] using hb
    intro hi hj
    have hx0 := sub_pos.mpr (of_decide_eq_true hi)
    have hy0 := sub_pos.mpr (of_decide_eq_true hj)
    unfold unionCost at hu
    linarith [mul_pos hx0 hy0]
  have h4 := pure_strict (r.times s) hg h0 hu h2 ht
  rw [h3,pairing,he] at h4
  exact ⟨_,ho.1,h4.le,fun _ _ => h4⟩

theorem control (hg : 1 < g) (h : Mixture g X x i) (jY : Mixture g Y y j) :
    Control g X Y x y i j := by
  induction h with
  | rr hp => exact Control.rr hg hp (jY.admit hg.le) jY.bounds.1 jY.bounds.2
  | blend _ _ ha hu hk h1 h2 => exact h1.mix h2 ha hu hk
  | pair hx hx' r =>
    induction jY with
    | rr hp => exact (Control.rr hg hp (rays_admit r hg.le hx le_rfl) hx hx').comm
    | pair hy hy' s => exact pure_control hg hx hx' hy hy' r s
    | blend _ _ ha hu hk h1 h2 => exact (h1.comm.mix h2.comm ha hu hk).comm
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.control, ``Qubit.Mixture.admit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Why a tighter pure-privacy representation still loses strictly at two copies. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X Y : Experiment Bit} {g u x y : ℝ}

theorem score_exists (hv : X.Valid) (a b : ℝ) : ∃ z, X.Score a b z := by
  obtain ⟨U,_,_,_,_,_,_,_,ho⟩ := jordan (herm_H hv a b)
  exact ⟨_,ho⟩

theorem tail_cost (h : Admissible X g y) (hu : g < u) {z : ℝ} (hz : X.Score 1 u z) :
    z ≤ y ∧ (0 < y → z=y → detR X.s = 0) := by
  simp only [Score,H,Complex.ofReal_one,one_smul] at hz
  obtain ⟨P,hp,hpp,he⟩ := maximizing_projection (diff_herm h.1 u) hz
  have hf : (P*diff X g).trace.re ≤ y := h.2.1 P hp
  rw [diff_value] at hf he
  have hs := (test_bounds hp h.1.2).1
  refine ⟨by linarith [mul_le_mul_of_nonneg_right hu.le hs],?_⟩
  intro hy hh
  have h0 : (P*X.s).trace.re=0 := by
    by_contra! hn
    linarith [mul_lt_mul_of_pos_right hu (lt_of_le_of_ne hs (Ne.symm hn))]
  have h1 := proj_annihilate hp.1 hpp h.1.2.1 h0
  by_contra hn
  have hdet : X.s.det ≠ 0 := by rw [← det_real h.1.2.1.isHermitian];exact_mod_cast hn
  have hP : P=0 := by
    have h2 := congrArg (fun A : Mat => A * X.s⁻¹) h1
    rwa [Matrix.mul_assoc,mul_nonsing_inv X.s (isUnit_iff_ne_zero.mpr hdet),
      mul_one,Matrix.zero_mul] at h2
  rw [hP] at he
  simp at he
  linarith

theorem sum_tail (h : Admissible X g y) (hg : 1 < g) (hy : 0 < y) (hy' : y < 1)
    (hu : g < u) {v w : ℝ} (hv : X.Score 1 u v) (hw : X.swap.Score 1 u w) :
    v+w < 2*y := by
  obtain ⟨h1,h2⟩ := tail_cost h hu hv
  obtain ⟨h3,h4⟩ := tail_cost (swap_valid h) hu hw
  by_contra! hn
  have hs := h2 hy (by linarith)
  have hr := h4 hy (by linarith)
  obtain ⟨d,hd,hd',r⟩ := pure_cost h hg.le hy.le hr hs
  have hg0 : 0 < g := by linarith
  have hu0 : 0 < u := by linarith
  have hlt : overlap u y < overlap g y := by
    exact mul_lt_mul_of_pos_left (add_lt_add_right (div_lt_div_of_pos_left hy hg0 hu) _)
      (sub_pos.mpr hy')
  have hle : overlap g y ≤ overlap g d := by
    unfold overlap
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hg.le) (sub_nonneg.mpr hd'),
      sq_le_sq₀ hd hy.le |>.mpr hd']
  have hmon : ∃ z, 0 ≤ z ∧ z < y ∧ overlap u z = overlap g d := by
    have hc : Continuous (overlap u) := by unfold overlap;fun_prop
    have h0 : overlap g d ≤ overlap u 0 := by simpa [overlap] using r.bounds.2
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hy.le hc.continuousOn ⟨hlt.le.trans hle,h0⟩
    exact ⟨z,hz.1,lt_of_le_of_ne hz.2 (by intro eq;rw [eq] at he;linarith),he⟩
  obtain ⟨z,hz,hz',he⟩ := hmon
  have ho := (r.exact_score (hg.le.trans hu.le) hz he.symm).unique hv
  linarith

theorem stretched (hg : 1 < g) (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1)
    (h : Admissible X (stretch g x) 0) (j : Admissible Y g y) :
    ∃ z, Cap (X.times Y) 1 1 z ∧ z < pairLimit g x y := by
  let u := stretch g x
  have hg0 : 0 < g := by linarith
  have hs := sub_pos.mpr hx'
  have hu : g < u := (lt_div_iff₀ hs).mpr (by nlinarith)
  have hu0 : 0 < u := by linarith
  obtain ⟨v,hv⟩ := score_exists j.1 1 u
  obtain ⟨w,hw⟩ := score_exists j.1.swap 1 u
  have he := sum_tail j hg hy hy' hu hv hw
  have hl : 0 < low u := by unfold low;positivity
  have h1 : Y.Score (1*low u) (1*high u) (low u*v) := by
    rw [one_mul,one_mul,show high u = low u*u by unfold high low;ring]
    exact hv.of_one hl.le
  have h2 : Y.Score (1*high u) (1*low u) (low u*w-(low u-high u)) := by
    have h0 : Y.swap.Score (low u) (high u) (low u*w) := by
      rw [show high u = low u*u by unfold high low;ring]
      exact hw.of_one hl.le
    rw [one_mul,one_mul]
    exact h0.reverse j.1.swap
  have h3 : Cap Y (1*high u) (1*low u) (low u*w-(low u-high u)) := h2.1
  refine ⟨_,h3.rr h1.1 j.1 h (hg.le.trans hu.le),?_⟩
  have h4 : pairLimit g x y = high u - low u + low u*(2*y) := by
    have hh : u+1 = (g+1)/(1-x) := by unfold u stretch;field_simp;ring
    unfold pairLimit high low
    rw [hh]
    unfold u stretch
    field_simp
    ring
  rw [h4]
  linarith [mul_lt_mul_of_pos_left he hl]
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.stretched, ``Qubit.sum_tail] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Pointwise and uniform strict deficits for every two-qubit product at equal multipliers. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open Set
open scoped Matrix.Norms.L2Operator
namespace Qubit
variable {X Y : Experiment Bit} {g x y : ℝ}

theorem qubit_pointwise (hg : 1 < g) (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) (h : Admissible X g x) (j : Admissible Y g y) :
    ∃ z, Cap (X.times Y) 1 1 z ∧ z < pairLimit g x y := by
  obtain ⟨a,i,hA,ha,ha'⟩ := certificate h hg.le hx.le hx'
  obtain ⟨b,k,hB,hb,hb'⟩ := certificate j hg.le hy.le hy'
  obtain ⟨z,hz,h1,h2⟩ := control hg hA hB
  have h0 : 0 < g+1 := by linarith
  have hlt : (a < x ∨ b < y) → z < pairLimit g x y := by
    intro hl
    apply lt_of_le_of_lt h1
    unfold pairLimit
    apply sub_lt_sub_left
    apply (div_lt_div_iff_of_pos_right h0).mpr
    rcases hl with hl|hl
    · nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hy'),
        mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (ha.trans hx'.le))]
    · nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hx'),
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hb.trans hy'.le))]
  rcases ha.eq_or_lt with he|hl
  · rcases hb.eq_or_lt with he'|hl
    · rcases ha' with hi|hl|h0'|hL
      · rcases hb' with hk|hl|h0'|hR
        · rw [he,he'] at h2
          exact ⟨z,hz,h2 hi hk⟩
        · exact ⟨z,hz,hlt (.inr hl)⟩
        · linarith
        · obtain ⟨w,hw,hw'⟩ := stretched hg hy hy' hx hx' hR h
          exact ⟨w,hw.comm,hw'.trans_eq (by unfold pairLimit;ring)⟩
      · exact ⟨z,hz,hlt (.inl hl)⟩
      · linarith
      · exact stretched hg hx hx' hy hy' hL j
    · exact ⟨z,hz,hlt (.inr hl)⟩
  exact ⟨z,hz,hlt (.inl hl)⟩

def feasible (g x : ℝ) := {v : Mat × Mat | Admissible ⟨v.1,v.2⟩ g x}

theorem compact_feasible (g x : ℝ) : IsCompact (feasible g x) := by
  have hh : IsClosed {A : Mat | State A} := by
    have he : {A : Mat | State A} = Set.Ici 0 ∩ {A : Mat | A.trace = 1} := by
      ext A
      simp [State,Matrix.nonneg_iff_posSemidef]
    rw [he]
    exact isClosed_Ici.inter (isClosed_eq (by unfold Matrix.trace;fun_prop) continuous_const)
  have hc (A B : Mat × Mat → Mat) (ha : Continuous A) (hb : Continuous B) :
      IsClosed {v | Private (A v) (B v) g x} := by
    simp only [Private,Set.ofPred_forall]
    apply isClosed_iInter
    intro T
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have h1 := effects_compact (ι := Bit)
  apply (h1.prod h1).of_isClosed_subset
  · change IsClosed ({v : Mat × Mat | State v.1 ∧ State v.2} ∩
      ({v | Private v.1 v.2 g x} ∩ {v | Private v.2 v.1 g x}))
    exact ((hh.preimage continuous_fst).inter (hh.preimage continuous_snd)).inter
      ((hc _ _ continuous_fst continuous_snd).inter (hc _ _ continuous_snd continuous_fst))
  · intro v hv
    exact ⟨state_effect hv.1.1,state_effect hv.1.2⟩

theorem feasible_nonempty (hg : 1 ≤ g) (hx : 0 ≤ x) : (feasible g x).Nonempty := by
  have hp : Private center center g x := by
    intro T ht
    rw [mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (sub_nonpos.mpr (le_mul_of_one_le_left (test_bounds ht center_state).1 hg)).trans hx
  exact ⟨(center,center),⟨center_state,center_state⟩,hp,hp⟩

theorem qubit_strict (hg : 1 < g) (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    ∃ z, z < pairLimit g x y ∧ ∀ X Y : Experiment Bit, Admissible X g x →
      Admissible Y g y → Cap (X.times Y) 1 1 z := by
  let F := fun v : (Mat × Mat) × (Mat × Mat) × Op TwoBits =>
    pairing v.2.2 (((Experiment.mk v.1.1 v.1.2).times ⟨v.2.1.1,v.2.1.2⟩).H 1 1)
  have hF : Continuous F := by
    simp only [F,pairing,times,H,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have hc := (compact_feasible g x).prod ((compact_feasible g y).prod (effects_compact (ι := TwoBits)))
  have hn : {A : Op TwoBits | Effect A}.Nonempty :=
    ⟨0,PosSemidef.zero,by rw [sub_zero];exact PosSemidef.one⟩
  obtain ⟨v,⟨h1,h2,h3⟩,hm⟩ := hc.exists_isMaxOn ((feasible_nonempty hg.le hx.le).prod
    ((feasible_nonempty hg.le hy.le).prod hn)) hF.continuousOn
  obtain ⟨w,hw,hl⟩ := qubit_pointwise hg hx hx' hy hy' h1 h2
  refine ⟨F v,lt_of_le_of_lt (hw _ h3) hl,?_⟩
  intro X Y h j T ht
  exact hm (a := ((X.r,X.s),(Y.r,Y.s),T)) ⟨h,j,ht⟩
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.qubit_pointwise, ``Qubit.qubit_strict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
