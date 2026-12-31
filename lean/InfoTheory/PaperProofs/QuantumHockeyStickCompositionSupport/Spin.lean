module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Dimension

@[expose] public section
/-! Reindexing a sequence of experiments without restricting the ancillary input. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] {a b x : ℝ}
  {X : Experiment ι} {Y : Experiment κ} {Z : Experiment ν} {k : ℕ}

def series (A : Fin k → Experiment ι) : Experiment (Fin k → ι) :=
  ⟨many (fun i => (A i).r), many (fun i => (A i).s)⟩

theorem series_valid {A : Fin k → Experiment ι} (h : ∀ i, (A i).Valid) :
    (series A).Valid :=
  ⟨many_state (fun i => (h i).1),many_state (fun i => (h i).2)⟩

theorem transfer_score (e : ι ≃ κ) (hr : Y.r.submatrix e e = X.r)
    (hs : Y.s.submatrix e e = X.s) : X.Score a b x ↔ Y.Score a b x := by
  have he : (Y.H a b).submatrix e e = X.H a b := by
    unfold H
    rw [← hr,← hs]
    rfl
  constructor
  · intro h
    apply reindex_optimum e
    rwa [he]
  · intro h
    apply reindex_optimum e.symm
    rw [← he,submatrix_submatrix,show e ∘ e.symm = id by ext; simp,submatrix_id_id]
    exact h

theorem rotate_score :
    (X.times (Y.times Z)).Score a b x ↔ (Y.times (X.times Z)).Score a b x := by
  let e : ι × (κ × ν) ≃ κ × (ι × ν) :=
    ⟨fun v => (v.2.1,v.1,v.2.2),fun v => (v.2.1,v.1,v.2.2),fun _ => rfl,fun _ => rfl⟩
  apply transfer_score e <;> ext i j <;> simp [e,times,mul_left_comm]

theorem series_step (A : Fin (k+1) → Experiment ι) (Z : Experiment ν) :
    ((A 0).times ((series (fun i : Fin k => A i.succ)).times Z)).Score a b x ↔
    ((series A).times Z).Score a b x := by
  let e : ι × ((Fin k → ι) × ν) ≃ (Fin (k+1) → ι) × ν :=
    (Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr (Fin.consEquiv (fun _ => ι)) (Equiv.refl ν))
  apply transfer_score e <;> ext i j <;>
    simp [e,times,series,many,Fin.prod_univ_succ,Fin.consEquiv_apply,mul_assoc]

theorem series_nil (A : Fin 0 → Experiment ι) (Z : Experiment ν) :
    Z.Score a b x ↔ ((series A).times Z).Score a b x := by
  let e : ν ≃ (Fin 0 → ι) × ν :=
    ⟨fun i => (Fin.elim0,i),Prod.snd,fun _ => rfl,fun i => Prod.ext
      (funext fun j => Fin.elim0 j) rfl⟩
  apply transfer_score e <;> ext i j <;> simp [e,times,series,many]

theorem unit_score : X.Score a b x ↔ (X.times unit).Score a b x := by
  let e : ι ≃ ι × Unit := ⟨fun i => (i,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩
  apply transfer_score e <;> ext i j <;>
    simp [e,times,unit]

open Lean in
run_cmd do
  for n in #[``series_valid, ``rotate_score, ``series_step, ``series_nil, ``unit_score] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Removing all exclusive flags in one calculation for an arbitrary number of factors. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a b x : ℝ} {X : Experiment ι} {k : ℕ}

def flags (X : Experiment ι) (c d : Fin k → ℝ) :=
  series fun i => X.flagged (c i) (d i)

def copiesOf (X : Experiment ι) (k : ℕ) := series fun _ : Fin k => X

set_option maxHeartbeats 800000 in
theorem all_flags_aux (hx : X.Valid) {κ : Type} [Fintype κ] [DecidableEq κ]
    {Z : Experiment κ} (hz : Z.Valid) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c d : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (h : ((copiesOf X k).times Z).Score (a * ∏ i, c i) (b * ∏ i, d i) x) :
    ((flags X c d).times Z).Score a b (x+a*(1-∏ i, c i)) := by
  induction k generalizing κ a b with
  | zero =>
    unfold flags
    apply (series_nil _ Z).mp
    unfold copiesOf at h
    have he := (series_nil _ Z).mpr h
    simpa using he
  | succ k ih =>
    let C (i : Fin k) := c i.succ
    let D (i : Fin k) := d i.succ
    have hc' (i : Fin k) : 0 ≤ C i ∧ C i ≤ 1 := hc i.succ
    have hd' (i : Fin k) : 0 ≤ D i ∧ D i ≤ 1 := hd i.succ
    have hv : (flags X C D).Valid :=
      series_valid fun i => hx.flagged (hc' i).1 (hc' i).2 (hd' i).1 (hd' i).2
    unfold copiesOf at h
    rw [Fin.prod_univ_succ c,Fin.prod_univ_succ d,← mul_assoc,← mul_assoc b] at h
    have h0 := (series_step (fun _ : Fin (k+1) => X) Z).mpr h
    have h1 := (rotate_score (X := X) (Y := copiesOf X k) (Z := Z)).mp h0
    have h2 := ih (hx.times hz) (mul_nonneg ha (hc 0).1) (mul_nonneg hb (hd 0).1)
      C D hc' hd' h1
    have h3 := rotate_score.mp h2
    have h4 := h3.times_flagged (hv.times hz) ha hb (hc 0).2 (hd 0).2
    unfold flags
    apply (series_step (fun i => X.flagged (c i) (d i)) Z).mp
    rw [Fin.prod_univ_succ,show x+a*(1-c 0*∏ i : Fin k, c i.succ) =
      x+a*c 0*(1-∏ i, C i)+a*(1-c 0) by unfold C; ring]
    exact h4

theorem all_flags (hx : X.Valid) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c d : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (h : (copiesOf X k).Score (a * ∏ i, c i) (b * ∏ i, d i) x) :
    (flags X c d).Score a b (x+a*(1-∏ i, c i)) :=
  unit_score.mpr (all_flags_aux hx unit_valid ha hb c d hc hd (unit_score.mp h))

open Lean in
run_cmd do
  for n in #[``all_flags] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact reverse testing formula for the heterogeneous four-dimensional family. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {g s p q w z t : ℝ} {k : ℕ}

theorem Family.core_copies (h : Family g s p q w z) (k : ℕ) (ht : 1/g^k < t) :
    ∃! c, 0 < c ∧ binomialS k p q w z c = 1/(t*s^k) ∧
      (copiesOf (corePair p q w z) k).Score 1 (t*s^k) (1-t*s^k+c) := by
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have he : 1/(t*s^k) < resolvent (words k p q) (words k w z) 0 := by
    rw [words_resolvent, copies_zero, h.hr, div_pow, ← div_div,
      div_lt_div_iff_of_pos_right (by positivity), div_lt_iff₀ ht0]
    linarith [(div_lt_iff₀ (by positivity : 0 < g^k)).mp ht]
  have hd := words_pos k h.hp h.hq
  have hw := words_pos k h.hw h.hz
  have hd1 := words_sum k h.hpq
  have hw1 := words_sum k h.hwz
  obtain ⟨c,⟨hc,hr⟩,hu⟩ := positive_root hd hw hw1 (by positivity) he
  simp_rw [← copies_resolvent, ← words_resolvent]
  refine ⟨c,⟨hc,hr,?_⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  change Optimum (((1 : ℝ) : ℂ) • tensor k (corePair p q w z).r -
    ((t*s^k : ℝ) : ℂ) • tensor k (corePair p q w z).s) _
  simp only [Complex.ofReal_one,one_smul,corePair,tensor_law,tensor_ket k h.weight_pos]
  exact weighted_optimum hd hw hd1 hw1 (by positivity) hc.le hr

def fourSeries (s p q w z : ℝ) (a : Fin k → ℝ) :=
  series fun i => four s p q w z (a i)

theorem Family.reverse_series (h : Family g s p q w z) (a : Fin k → ℝ)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (ht0 : 0 < t) (ht : t < g^k) :
    ∃! c, 0 < c ∧ binomialS k p q w z c = t/s^k ∧
      (fourSeries s p q w z a).swap.Score 1 t
        (1 - (∏ i, a i*s) + (∏ i, a i*s) / s^k * t*c) := by
  have hg : 0 < g := by linarith [h.hg]
  have hs := h.hs
  have hr : 1/g^k < 1/t := one_div_lt_one_div_of_lt ht0 ht
  have hh := h.core_copies k hr
  rw [show 1/(1/t*s^k) = t/s^k by field_simp] at hh
  obtain ⟨c,⟨hc,he,hv⟩,hu⟩ := hh
  have ha' (i : Fin k) : 0 ≤ a i ∧ a i ≤ 1 := ⟨(ha i).1.le,(ha i).2⟩
  have hb' (i : Fin k) : 0 ≤ a i*s ∧ a i*s ≤ 1 :=
    ⟨mul_nonneg (ha' i).1 hs.le,(mul_le_of_le_one_right (ha' i).1 h.hu.le).trans (ha' i).2⟩
  have hprod : ∏ i, a i*s = (∏ i, a i)*s^k := by simp [prod_mul_distrib]
  have hp : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => (ha' i).1
  have h0 := hv.of_one (mul_nonneg ht0.le hp)
  rw [show t*(∏ i, a i)*(1/t*s^k) = 1*(∏ i, a i*s) by rw [hprod];field_simp] at h0
  have h1 := all_flags h.core_valid ht0.le zero_le_one a (fun i => a i*s) ha' hb' h0
  have h2 := h1.reverse (series_valid fun i =>
    h.core_valid.flagged (ha' i).1 (ha' i).2 (hb' i).1 (hb' i).2)
  refine ⟨c,⟨hc,he,?_⟩,?_⟩
  · rw [hprod,mul_div_cancel_right₀ _ (pow_ne_zero _ hs.ne')]
    convert h2 using 1
    · rfl
    field_simp
    ring
  intro y hy
  have h4 := words_pos k h.hp h.hq
  have h5 := words_pos k h.hw h.hz
  have hn : 1/(1/t*s^k) < resolvent (words k p q) (words k w z) 0 := by
    rw [words_resolvent, copies_zero, h.hr, div_pow, ← div_div,
      div_lt_div_iff_of_pos_right (by positivity), div_lt_iff₀ (by positivity : 0 < 1/t)]
    linarith [(div_lt_iff₀ (by positivity : 0 < g^k)).mp hr]
  have h6 := positive_root h4 h5 (words_sum k h.hwz) (by positivity) hn
  rw [show 1/(1/t*s^k) = t/s^k by field_simp] at h6
  simp_rw [← copies_resolvent,← words_resolvent] at hy he
  exact h6.unique ⟨hy.1,hy.2.1⟩ ⟨hc,he⟩

open Lean in
run_cmd do
  for n in #[``Family.reverse_series] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Supporting a compact slice of the effects by a scalar Lagrange multiplier. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pairing (T H : Op ι) := (T*H).trace.re

omit [DecidableEq ι] in
theorem pairing_blend (T S H : Op ι) (a : ℝ) :
    pairing (blend T S a) H = a * pairing T H + (1-a) * pairing S H := by
  simp [pairing,blend,add_mul,smul_mul_assoc,trace_add,trace_smul]

omit [Fintype ι] in
theorem blend_effect {T S : Op ι} (ht : Effect T) (hs : Effect S) {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a ≤ 1) : Effect (blend T S a) := by
  have ha : (0 : ℂ) ≤ a := by exact_mod_cast h0
  have hb : (0 : ℂ) ≤ ((1-a : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr h1
  refine ⟨(ht.1.smul ha).add (hs.1.smul hb),?_⟩
  have he : 1 - blend T S a = blend (1-T) (1-S) a := by
    simp only [blend,Complex.ofReal_sub,Complex.ofReal_one]
    module
  rw [he]
  exact (ht.2.smul ha).add (hs.2.smul hb)

omit [DecidableEq ι] in
theorem continuous_pairing (H : Op ι) : Continuous (fun T => pairing T H) := by
  unfold pairing Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply]
  fun_prop

def Slice (H J : Op ι) (x : ℝ) : Prop :=
  (∀ T, Effect T → pairing T J = 0 → pairing T H ≤ x) ∧
  (∃ T, Effect T ∧ pairing T J = 0 ∧ pairing T H = x)

theorem slice_exists (H J : Op ι) : ∃ x, Slice H J x := by
  have hc := effects_compact (ι := ι) |>.inter_right
    (isClosed_eq (continuous_pairing J) (continuous_const (y := (0 : ℝ))))
  have he : Effect (0 : Op ι) := ⟨PosSemidef.zero,by rw [sub_zero]; exact PosSemidef.one⟩
  obtain ⟨P,⟨hp,hz⟩,hm⟩ := hc.exists_isMaxOn ⟨0,he,by simp [pairing]⟩
    (continuous_pairing H).continuousOn
  exact ⟨pairing P H,fun T ht he => hm ⟨ht,he⟩,P,hp,hz,rfl⟩

variable {H J T S : Op ι} {x : ℝ}

theorem compare_slopes (h : Slice H J x) (ht : Effect T) (hs : Effect S)
    (hn : pairing T J < 0) (hp : 0 < pairing S J) :
    (x-pairing T H)/pairing T J ≤ (x-pairing S H)/pairing S J := by
  let a := pairing S J / (pairing S J - pairing T J)
  have hd := sub_pos.mpr (hn.trans hp)
  have h0 : 0 ≤ a := (div_pos hp hd).le
  have h1 : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hz : pairing (blend T S a) J = 0 := by
    rw [pairing_blend]
    unfold a
    field_simp
    ring
  have hu := h.1 _ (blend_effect ht hs h0 h1) hz
  rw [pairing_blend] at hu
  unfold a at hu
  field_simp at hu
  rw [div_le_iff_of_neg hn,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith

theorem slice_multiplier (h : Slice H J x) (ht : Effect T) (hs : Effect S)
    (hn : pairing T J < 0) (hp : 0 < pairing S J) :
    ∃ r : ℝ, Optimum (H + (r : ℂ) • J) x := by
  let L : Set ℝ := {u | ∃ M, Effect M ∧ pairing M J < 0 ∧ u=(x-pairing M H)/pairing M J}
  have hne : L.Nonempty := ⟨_,T,ht,hn,rfl⟩
  have hbd : BddAbove L := by
    refine ⟨(x-pairing S H)/pairing S J,?_⟩
    rintro _ ⟨M,hm,hm',rfl⟩
    exact compare_slopes h hm hs hm' hp
  let r := sSup L
  have he (M : Op ι) : (M*(H+(r : ℂ) • J)).trace.re = pairing M H + r*pairing M J := by
    simp [pairing,mul_add,trace_add,trace_smul]
  obtain ⟨P,hP,hz,hx⟩ := h.2
  refine ⟨r,?_,P,hP,by rw [he,hz,hx,mul_zero,add_zero]⟩
  intro M hm
  rw [he]
  rcases lt_trichotomy (pairing M J) 0 with hM|hM|hM
  · have hl : (x-pairing M H)/pairing M J ≤ r := le_csSup hbd ⟨M,hm,hM,rfl⟩
    linarith [(div_le_iff_of_neg hM).mp hl]
  · rw [hM,mul_zero,add_zero]
    exact h.1 M hm hM
  · have hu : r ≤ (x-pairing M H)/pairing M J := by
      apply csSup_le hne
      rintro _ ⟨N,hN,hN',rfl⟩
      exact compare_slopes h hN hm hN' hM
    linarith [(le_div_iff₀ hM).mp hu]

open Lean in
run_cmd do
  for n in #[``slice_exists, ``slice_multiplier] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Symmetry reduction on a two-qubit product basis. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def gamma (A : Op (ι × κ)) : Op (ι × κ) :=
  of fun i j => A (i.1,j.2) (j.1,i.2)

def PPT (T : Op (ι × κ)) := Effect T ∧ Effect (gamma T)

def PptOpt (H : Op (ι × κ)) (x : ℝ) :=
  (∀ T, PPT T → pairing T H ≤ x) ∧ ∃ T, PPT T ∧ pairing T H = x

omit [DecidableEq ι] [DecidableEq κ] in
theorem gamma_pair (T H : Op (ι × κ)) : pairing (gamma T) H = pairing T (gamma H) := by
  let e : ((ι × κ) × (ι × κ)) ≃ ((ι × κ) × (ι × κ)) :=
    ⟨fun v => ((v.1.1,v.2.2),(v.2.1,v.1.2)),
     fun v => ((v.1.1,v.2.2),(v.2.1,v.1.2)),fun _ => rfl,fun _ => rfl⟩
  have h := Equiv.sum_comp e (fun v => T v.1 v.2 * gamma H v.2 v.1)
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  exact congrArg Complex.re h

abbrev TwoBits := Bit × Bit
def spin : Op TwoBits := of fun i j =>
  if i.1 = j.1 ∨ i.2 = j.2 then 0 else if i.1 = i.2 then -1 else 1

theorem gamma_spin : gamma spin = -spin := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [spin,gamma]

theorem spin_tr : spin.trace = 0 := by simp [trace,spin]

theorem spin_square : spin*spin = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spin,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]

theorem spin_sym : spinᵀ = spin ∧ spinᴴ = spin := by
  constructor <;> ext ⟨i,j⟩ ⟨k,l⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [spin]

theorem spin_signs : ∃ T S, Effect T ∧ Effect S ∧ pairing T spin < 0 ∧ 0 < pairing S spin := by
  let S := (1/2 : ℂ) • (1+spin)
  have hs : Effect S := by
    apply projection_effect
    · simp [S,conjTranspose_add,conjTranspose_smul,spin_sym.2]
    · unfold S
      rw [smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,spin_square]
      module
  have he : pairing S spin = 2 := by
    unfold pairing S
    rw [smul_mul_assoc,add_mul,one_mul,spin_square,trace_smul,trace_add,spin_tr]
    norm_num [trace_one,TwoBits,Bit]
  refine ⟨1-S,S,complement hs,hs,?_,by linarith⟩
  unfold pairing at he ⊢
  rw [sub_mul,one_mul,trace_sub,spin_tr,Complex.sub_re,he]
  norm_num

theorem spin_zero {T : Op TwoBits} (ht : Effect T) (hs : Tᵀ = T)
    (hz : pairing T spin = 0) : gamma T = T := by
  have hsym (i j : TwoBits) : T j i = T i j := congrFun (congrFun hs i) j
  have hreal (i j : TwoBits) : (T i j).im = 0 := by
    have he := congrFun (congrFun (show Tᴴ = T from ht.1.isHermitian) i) j
    rw [conjTranspose_apply,hsym] at he
    have him := congrArg Complex.im he
    simp at him
    linarith
  have h1 := hsym (0,0) (1,1)
  have h2 := hsym (0,1) (1,0)
  norm_num [pairing,trace,Matrix.mul_apply,spin,Fintype.sum_prod_type,Fin.sum_univ_two,h1,h2] at hz
  have he : T (0,0) (1,1) = T (0,1) (1,0) :=
    Complex.ext (by linarith) (by rw [hreal,hreal])
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [gamma,h1,h2,he] <;> exact hsym _ _

open Lean in
run_cmd do
  for n in #[``gamma_pair, ``spin_signs, ``spin_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
