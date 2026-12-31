module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitTotal
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitPrivacy
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Spin
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.PptAmplification

@[expose] public section
/-! Single-copy weighted dominance at unit multiplier and pure-ancilla closure. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X : Experiment ι} {Y : Experiment κ} {g d h u y x a b : ℝ}

theorem weighted_upper (hX : Admissible X g d) (hg : 1 ≤ g) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {T : Op ι} (ht : Effect T) :
    pairing T (X.H a b) ≤ curve g d a b := by
  rcases hg.eq_or_lt with rfl|hg
  · have h₁ : (T*diff X 1).trace.re ≤ d := hX.2.1 _ ht
    rw [diff_value,one_mul] at h₁
    have h₂ := (test_bounds ht hX.1.1).2
    have h₃ := (test_bounds ht hX.1.2).1
    simp [pairing,H,mul_sub,trace_sub,trace_smul,curve,responseCurve,high,low]
    rcases le_total a b with he|he
    · rw [max_eq_right (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_right he h₃]
    · rw [max_eq_left (by linarith)]
      linarith [mul_le_mul_of_nonneg_left h₁ hb,mul_le_mul_of_nonneg_right
        (sub_nonneg.mpr he) (sub_nonneg.mpr h₂)]
  rw [← curve_exact hg.le hd hd' ha hb]
  exact classical_upper hX hg ha hb ht

theorem rays_admit (r : Rays X h) (hg : 1 ≤ g) (hd : 0 ≤ d)
    (he : overlap g d ≤ h) : Admissible X g d := by
  have hg0 : 0 < g := by linarith
  have h0 : ∃ e, 0 ≤ e ∧ e ≤ d ∧ h = overlap g e := by
    rcases r.bounds.2.eq_or_lt with hh|hh
    · exact ⟨0,le_rfl,hd,by simp [overlap,hh]⟩
    obtain ⟨e,he0,he'⟩ := loss_root hg (mul_pos hg0 (sub_pos.mpr hh))
    refine ⟨e,he0.le,?_,?_⟩
    · by_contra! hde
      unfold overlap at he
      field_simp at he
      have hm := loss_strict hg hd hde
      unfold loss at hm he'
      linarith
    unfold loss at he'
    unfold overlap
    field_simp
    linarith
  obtain ⟨e,h₁,h₂,h₃⟩ := h0
  have h4 := r.exact_score hg h₁ h₃
  have h5 := r.flip.exact_score hg h₁ h₃
  simp only [Score,H,Complex.ofReal_one,one_smul] at h4 h5
  exact ⟨r.valid,fun T hT => (h4.1 _ hT).trans h₂,fun T hT => (h5.1 _ hT).trans h₂⟩

theorem overlap_merge (hg : 1 ≤ g) (hu : 1 ≤ u) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (he : overlap g x ≤ h) :
    overlap (max g u) (unionCost x y) ≤ overlap u y*h := by
  have hg0 : 0 < g := by linarith
  have hu0 : 0 < u := by linarith
  have h1 : 0 ≤ overlap u y := mul_nonneg (sub_nonneg.mpr hy') (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left he h1)
  unfold overlap unionCost
  rw [sub_sub_cancel]
  have h2 := div_le_div_of_nonneg_left hx hg0 (le_max_left g u)
  have h3 := div_le_div_of_nonneg_left hy hu0 (le_max_right g u)
  have h4 : (1-(1-x)*(1-y))/max g u ≤ x/max g u+y/max g u := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h5 : 1+(1-(1-x)*(1-y))/max g u ≤ (1+y/u)*(1+x/g) := by
    nlinarith [mul_nonneg (div_nonneg hy hu0.le) (div_nonneg hx hg0.le)]
  apply le_trans (mul_le_mul_of_nonneg_left h5 (mul_nonneg (sub_nonneg.mpr hx')
    (sub_nonneg.mpr hy')))
  exact le_of_eq (by ring)

theorem pure_strict (r : Rays X h) (hg : 1 < g) (hd : 0 ≤ d) (hd' : d < 1)
    (he : overlap g d ≤ h) {T : Op ι} (ht : Effect T) :
    pairing T (X.H 1 1) < 1-2*(1-d)/(g+1) := by
  let e := Real.sqrt (1-h)
  have h1 : e^2=1-h := Real.sq_sqrt (sub_nonneg.mpr r.bounds.2)
  have h2 : h = overlap 1 e := by unfold overlap;rw [div_one];nlinarith
  have hu := r.exact_score le_rfl (show 0 ≤ e from Real.sqrt_nonneg _) h2
  apply lt_of_le_of_lt (hu.1 _ ht)
  have hg0 : 0 < g := by linarith
  have hp : 0 < 1-2*(1-d)/(g+1) := by
    rw [sub_pos,div_lt_iff₀ (by positivity : 0 < g+1)]
    linarith
  have hid : (1-2*(1-d)/(g+1))^2-(1-overlap g d) =
      (1-d)*(g+d)*(g-1)^2/(g*(g+1)^2) := by unfold overlap;field_simp;ring
  have hs := sub_pos.mpr hd'
  have hj := sub_pos.mpr hg
  have hlt : 0 < (1-d)*(g+d)*(g-1)^2/(g*(g+1)^2) := by positivity
  nlinarith
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.weighted_upper, ``Qubit.rays_admit, ``Qubit.pure_strict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Passing arbitrary effect bounds through purely private ancillary inputs. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    {X : Experiment ι} {Y : Experiment κ} {Z : Experiment ν}
    {a b g x y : ℝ}

def Cap (X : Experiment ι) (a b x : ℝ) :=
  ∀ T, Effect T → pairing T (X.H a b) ≤ x

theorem Cap.transfer (e : ι ≃ κ) (hr : Y.r.submatrix e e = X.r)
    (hs : Y.s.submatrix e e = X.s) (h : Cap X a b x) : Cap Y a b x := by
  intro T ht
  unfold pairing
  rw [← trace_reindex _ _ e]
  have he : (Y.H a b).submatrix e e = X.H a b := by unfold H;rw [← hr,← hs];rfl
  rw [he]
  exact h _ (compress_effect ht e.injective)

theorem Cap.comm (h : Cap (X.times Y) a b x) : Cap (Y.times X) a b x := by
  apply Cap.transfer (Equiv.prodComm ι κ) _ _ h <;> ext i j <;> simp [times,mul_comm]

theorem Cap.rotate (h : Cap ((X.times Y).times Z) a b x) :
    Cap (X.times (Y.times Z)) a b x := by
  apply Cap.transfer (Equiv.prodAssoc ι κ ν) _ _ h <;>
    ext i j <;> simp [times,mul_assoc]

theorem Cap.rotate' (h : Cap (X.times (Y.times Z)) a b x) :
    Cap ((X.times Y).times Z) a b x := by
  apply Cap.transfer (Equiv.prodAssoc ι κ ν).symm _ _ h <;>
    ext i j <;> simp [times,mul_assoc]

theorem pure_order (h : X.Valid) (hp : Private X.r X.s g 0) :
    ((g : ℂ) • X.s-X.r).PosSemidef := by
  obtain ⟨A,B,_,hs,_,_,_,_,ho⟩ := jordan (diff_herm h g)
  obtain ⟨T,ht,he⟩ := ho.2
  have hz := tr_zero hs.hx (le_antisymm (he.symm.trans_le (hp T ht)) (psd_trace hs.hx))
  have hh := hs.sub
  rw [hz,zero_sub] at hh
  rw [← neg_sub,← show diff X g=X.r-(g : ℂ) • X.s from rfl,hh,neg_neg]
  exact hs.hy

theorem response_states (h : Admissible X g 0) (hg : 1 < g) :
    State (response g X.r X.s) := by
  have hp : (0 : ℂ) ≤ (g : ℂ)-1 := by exact_mod_cast (sub_pos.mpr hg).le
  have hn : (g : ℂ)-1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hg).ne'
  refine ⟨(pure_order h.1.swap h.2.2).smul (inv_nonneg.mpr hp),?_⟩
  rw [response,trace_smul,trace_sub,trace_smul,h.1.1.2,h.1.2.2,
    smul_eq_mul,smul_eq_mul,mul_one,inv_mul_cancel₀ hn]

theorem rr_states (h : Admissible X g 0) (hg : 1 ≤ g) :
    ∃ P Q : Op ι, State P ∧ State Q ∧
      X.r = (high g : ℂ) • P + (low g : ℂ) • Q ∧
      X.s = (low g : ℂ) • P + (high g : ℂ) • Q := by
  rcases hg.eq_or_lt with h1|h1
  · subst g
    have hp := pure_order h.1 h.2.1
    rw [Complex.ofReal_one,one_smul] at hp
    have hs := sub_eq_zero.mp (tr_zero hp (by rw [trace_sub,h.1.2.2,h.1.1.2];simp))
    refine ⟨X.r,X.r,h.1.1,h.1.1,?_,?_⟩ <;>
      rw [← add_smul,← Complex.ofReal_add] <;> norm_num [high,low,hs]
  exact ⟨_,_,response_states h h1,response_states ⟨h.1.swap,h.2.2,h.2.1⟩ h1,
    reconstruct h1 _ _,by rw [add_comm];exact reconstruct h1 _ _⟩

theorem Cap.state_side (h : Cap X a b x) (hv : X.Valid)
    {A : Op κ} (hs : State A) {T : Op (κ × ι)} (ht : Effect T) :
    pairing T (A ⊗ₖ X.H a b) ≤ x := by
  obtain ⟨U,V,_,hsplit,_,_,_,_,ho⟩ := jordan (herm_H hv a b)
  obtain ⟨P,hp,he⟩ := ho.2
  have hu : U.trace.re ≤ x := he.symm.trans_le (h _ hp)
  rw [pairing,hsplit.sub,kron_sub,mul_sub,trace_sub,Complex.sub_re]
  apply le_trans (sub_le_self _ (positivePairing ht.1 (hs.1.kronecker hsplit.hy)))
  apply le_trans (psd_bound ht (hs.1.kronecker hsplit.hx))
  rwa [trace_kronecker,hs.2,one_mul]

theorem Cap.rr (h : Cap X (a*high g) (b*low g) x)
    (j : Cap X (a*low g) (b*high g) y) (hv : X.Valid)
    (hp : Admissible Y g 0) (hg : 1 ≤ g) :
    Cap (Y.times X) a b (x+y) := by
  obtain ⟨P,Q,hP,hQ,h1,h2⟩ := rr_states hp hg
  intro T ht
  have he : (Y.times X).H a b =
      P ⊗ₖ X.H (a*high g) (b*low g) + Q ⊗ₖ X.H (a*low g) (b*high g) := by
    simp only [H,times,h1,h2]
    ext i j
    simp only [kroneckerMap_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,Complex.ofReal_mul]
    ring
  rw [he,pairing,mul_add,trace_add,Complex.add_re]
  exact add_le_add (h.state_side hv hP ht) (j.state_side hv hQ ht)
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.Cap.rr, ``Qubit.Cap.transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Recursive upper bound with a pending pure experiment and arbitrary thresholds. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X Y : Experiment Bit} {R : Experiment ι} {Z : Experiment κ}
  {a b g x y t : ℝ} {k : ℕ}

theorem Cap.mono (h : Cap Z a b x) (he : x ≤ y) : Cap Z a b y := fun T ht => (h T ht).trans he

omit [DecidableEq κ] in
theorem mix_pairing (X Y : Experiment Bit) (Z : Experiment κ) (T : Op (Bit × κ)) (a b t : ℝ) :
    pairing T (((mixPair X Y t).times Z).H a b) =
    t*pairing T ((X.times Z).H a b)+(1-t)*pairing T ((Y.times Z).H a b) := by
  have he : ((mixPair X Y t).times Z).H a b =
      blend ((X.times Z).H a b) ((Y.times Z).H a b) t := by
    ext i j
    simp only [mixPair,blend,H,times,kroneckerMap_apply,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact blend_test _ _ _ _

theorem Cap.mix (h : Cap (X.times Z) a b x) (j : Cap (Y.times Z) a b y)
    (ht : 0 < t) (hu : t ≤ 1) : Cap ((mixPair X Y t).times Z) a b (t*x+(1-t)*y) := by
  intro T hT
  rw [mix_pairing]
  exact add_le_add (mul_le_mul_of_nonneg_left (h T hT) ht.le)
    (mul_le_mul_of_nonneg_left (j T hT) (sub_nonneg.mpr hu))

theorem Cap.exchange (h : Cap (Z.times (X.times R)) a b x) :
    Cap (X.times (Z.times R)) a b x := by
  let e : κ × (Bit × ι) ≃ Bit × (κ × ι) :=
    ⟨fun v => (v.2.1,v.1,v.2.2),fun v => (v.2.1,v.1,v.2.2),fun _ => rfl,fun _ => rfl⟩
  apply Cap.transfer e _ _ h <;> ext i j <;> simp [e,times,mul_left_comm]

def Pending (A : Fin k → Experiment Bit) (G D : Fin k → ℝ) :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {R : Experiment ι} {h g x a b : ℝ},
    Rays R h → 1 ≤ g → 0 ≤ x → x ≤ 1 → overlap g x ≤ h → 0 ≤ a → 0 ≤ b →
      Cap ((series A).times R) a b (total G D g x a b)

theorem pending_nil (A : Fin 0 → Experiment Bit) (G D : Fin 0 → ℝ) : Pending A G D := by
  intro ι _ _ R h g x a b hr hg hx hx' he ha hb
  have hh : Cap R a b (curve g x a b) := fun _ ht =>
    weighted_upper (rays_admit hr hg hx he) hg hx hx' ha hb ht
  have h0 : total G D g x a b = curve g x a b := by
    simp [total,prior,revPrior]
  rw [h0]
  let e : ι ≃ (Fin 0 → Bit) × ι :=
    ⟨fun i => (Fin.elim0,i),Prod.snd,fun _ => rfl,fun i => Prod.ext
      (funext fun j => Fin.elim0 j) rfl⟩
  apply Cap.transfer e _ _ hh <;> ext i j <;> simp [e,times,series,many]

theorem pending_head {G D : Fin k → ℝ} {A : Fin k → Experiment Bit}
    (ih : Pending A G D) (hv : (series A).Valid)
    {u d h : ℝ} {i : Bool} (hm : Mixture u X d i) (hu : 1 ≤ u)
    (hr : Rays R h) (hg : 1 ≤ g) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : overlap g x ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Cap (X.times ((series A).times R)) a b (bridge G D g x u d a b) := by
  induction hm with
  | rr hp =>
    obtain ⟨h1,h2,_⟩ := prob hu
    rw [bridge_zero]
    exact (ih hr hg hx hx' he (mul_nonneg ha h1) (mul_nonneg hb h2)).rr
      (ih hr hg hx hx' he (mul_nonneg ha h2) (mul_nonneg hb h1)) (hv.times hr.valid) hp hu
  | @pair X y hy hy' hyx =>
    have h0 : 0 ≤ unionCost x y := by
      unfold unionCost
      nlinarith [mul_nonneg (sub_nonneg.mpr hx') hy]
    have h1 : unionCost x y ≤ 1 := sub_le_self _
      (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy'))
    have hu' := ih (hyx.times hr) (hg.trans (le_max_left _ _)) h0 h1
      (overlap_merge hg hu hx hx' hy hy' he) ha hb
    exact hu'.exchange.mono (bridge_merge _ _ hg hu hx' hy' _ _)
  | blend _ _ ht ht' _ ih1 ih2 =>
    rw [bridge_affine]
    exact ih1.mix ih2 ht ht'

set_option maxHeartbeats 500000 in
theorem pending {G D : Fin k → ℝ} {A : Fin k → Experiment Bit} (hl : Legal G D)
    (hv : ∀ i, Admissible (A i) (G i) (D i)) : Pending A G D := by
  induction k with
  | zero => exact pending_nil A G D
  | succ k ih =>
    intro ι _ _ R h g x a b hr hg hx hx' he ha hb
    let B (i : Fin k) := A i.succ
    have hl' : Legal (tail G) (tail D) := fun i => hl i.succ
    have ih' : Pending B (tail G) (tail D) := ih (A := B) hl' (fun i => hv i.succ)
    have hb' : (series B).Valid := series_valid fun i => (hv i.succ).1
    obtain ⟨d,i,hm,hd,_⟩ := certificate (hv 0) (hl 0).1 (hl 0).2.1 (hl 0).2.2
    have h0 := pending_head ih' hb' hm (hl 0).1 hr hg hx hx' he ha hb
    have h1 := h0.mono (bridge_mono hl' hg (hl 0).1 hx' ha hb hd)
    let e : Bit × ((Fin k → Bit) × ι) ≃ (Fin (k+1) → Bit) × ι :=
      (Equiv.prodAssoc _ _ _).symm.trans
        (Equiv.prodCongr (Fin.consEquiv (fun _ => Bit)) (Equiv.refl ι))
    rw [total_succ hl hg hx' ha hb]
    apply Cap.transfer e _ _ h1 <;> ext i j <;>
      simp [e,times,series,many,Fin.prod_univ_succ,Fin.consEquiv_apply,mul_assoc,B]

def benchmarkK (G D : Fin k → ℝ) (t : ℝ) :=
  ∑ v, max (prior G D 1 v-revPrior G D t v) 0

theorem qubit_composition {G D : Fin k → ℝ} {A : Fin k → Experiment Bit} (hl : Legal G D)
    (hv : ∀ i, Admissible (A i) (G i) (D i)) (ht : 0 ≤ t) :
    Cap (series A) 1 t (benchmarkK G D t) := by
  have hu : Rays unit 1 := by
    refine ⟨unit_valid,by simp [unit],by simp [unit],?_,by simp [unit],by simp [unit]⟩
    simp [unit]
  have h0 := pending hl hv hu le_rfl (show (0 : ℝ) ≤ 0 from le_rfl) zero_le_one
    (by simp [overlap]) zero_le_one ht
  have he : total G D 1 0 1 t = benchmarkK G D t := by
    apply sum_congr rfl
    intro v _
    have hh (a b : ℝ) : curve 1 0 a b = max (a-b) 0 := by
      simp [curve,responseCurve,high,low]
      rcases le_total a b with h|h
      · rw [max_eq_right (by linarith),max_eq_right (by linarith)]
        ring
      · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
        ring
    exact hh _ _
  rw [he] at h0
  let e : ((Fin k → Bit) × Unit) ≃ (Fin k → Bit) :=
    ⟨Prod.fst,fun i => (i,()),fun _ => rfl,fun _ => rfl⟩
  apply Cap.transfer e _ _ h0 <;> ext i j <;> simp [e,times,unit]
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.qubit_composition, ``Qubit.pending] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
