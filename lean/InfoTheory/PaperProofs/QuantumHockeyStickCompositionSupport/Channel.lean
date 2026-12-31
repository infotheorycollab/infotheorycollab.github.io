module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.TheoremTwo
public import Mathlib.Tactic.Module

@[expose] public section
/-! Exact positive parts and the equality conditions for a maximizing projection. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment
open scoped Matrix MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Split (H X Y : Op ι) : Prop where
  hx : X.PosSemidef
  hy : Y.PosSemidef
  sub : H = X-Y
  orth : X*Y = 0

theorem jordan {H : Op ι} (hh : H.IsHermitian) :
    ∃ X Y P : Op ι, Split H X Y ∧ Effect P ∧ P*P=P ∧ P*X=X ∧ P*Y=0 ∧
      Optimum H X.trace.re := by
  let v := hh.eigenvalues
  let xp : ι → ℂ := fun i => ↑(max (v i) 0)
  let xn : ι → ℂ := fun i => ↑(max (-v i) 0)
  let e : ι → ℂ := fun i => if 0 < v i then 1 else 0
  let U := Unitary.conjStarAlgAut ℂ (Op ι) hh.eigenvectorUnitary
  have pos (d : ι → ℂ) (hd : ∀ i, 0 ≤ d i) : (U (diagonal d)).PosSemidef := by
    exact (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same _
  have hx := pos xp (fun i => by unfold xp; exact_mod_cast le_max_right (v i) 0)
  have hy := pos xn (fun i => by unfold xn; exact_mod_cast le_max_right (-v i) 0)
  have hp := pos e (fun i => by unfold e; split <;> simp)
  have hs : H = U (diagonal xp) - U (diagonal xn) := by
    rw [← map_sub, diagonal_sub]
    conv_lhs => rw [hh.spectral_theorem]
    apply congrArg U
    congr 1
    funext i
    change (v i : ℂ) = xp i - xn i
    unfold xp xn
    by_cases hi : 0 ≤ v i
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      simp
    · rw [max_eq_right (le_of_not_ge hi), max_eq_left (neg_nonneg.mpr (le_of_not_ge hi))]
      simp
  have hxy : U (diagonal xp) * U (diagonal xn) = 0 := by
    rw [← map_mul, diagonal_mul_diagonal, ← map_zero U, ← diagonal_zero]
    apply congrArg U
    congr 1
    funext i
    by_cases hi : 0 ≤ v i
    · simp [xn,max_eq_right (neg_nonpos.mpr hi)]
    · simp [xp,max_eq_right (le_of_not_ge hi)]
  have hpp : U (diagonal e) * U (diagonal e) = U (diagonal e) := by
    rw [← map_mul, diagonal_mul_diagonal]
    apply congrArg U
    congr 1
    funext i
    unfold e
    split <;> simp
  have hpx : U (diagonal e) * U (diagonal xp) = U (diagonal xp) := by
    rw [← map_mul, diagonal_mul_diagonal]
    apply congrArg U
    congr 1
    funext i
    by_cases hi : 0 < v i
    · simp [e,hi]
    · simp [xp,max_eq_right (le_of_not_gt hi)]
  have hpy : U (diagonal e) * U (diagonal xn) = 0 := by
    rw [← map_mul, diagonal_mul_diagonal, ← map_zero U, ← diagonal_zero]
    apply congrArg U
    congr 1
    funext i
    by_cases hi : 0 < v i
    · simp [xn,max_eq_right (neg_nonpos.mpr hi.le)]
    · simp [e,hi]
  have he := projection_effect hp.isHermitian hpp
  exact ⟨_,_,_,⟨hx,hy,hs,hxy⟩,he,hpp,hpx,hpy,jordan_optimum hs hx hy he hpx hpy⟩

omit [DecidableEq ι] in
theorem tr_zero {X : Op ι} (hx : X.PosSemidef) (h : X.trace.re = 0) : X = 0 := by
  apply hx.trace_eq_zero_iff.mp
  exact Complex.ext h (Complex.le_def.mp hx.trace_nonneg).2.symm

theorem proj_annihilate {P X : Op ι} (hp : P.PosSemidef) (hpp : P*P=P)
    (hx : X.PosSemidef) (h : (P*X).trace.re = 0) : P*X = 0 := by
  have hsa : Pᴴ = P := hp.isHermitian
  have hz : P*X*Pᴴ = 0 := by
    apply tr_zero (hx.mul_mul_conjTranspose_same P)
    rw [trace_mul_cycle, hsa, hpp, h]
  let D := CFC.sqrt X
  have hd : D*D = X := CFC.sqrt_mul_sqrt_self X hx.nonneg
  have hds : Dᴴ = D := (CFC.sqrt_nonneg X).isSelfAdjoint
  have he : P*D = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul,hds,← Matrix.mul_assoc, Matrix.mul_assoc P D D,hd,hz]
  rw [← hd,← Matrix.mul_assoc,he,Matrix.zero_mul]

theorem equality_projection {H P : Op ι} {a : ℝ} (hh : H.IsHermitian)
    (hp : Effect P) (hpp : P*P=P) (hval : (P*H).trace.re = a)
    (hu : ∀ T : Op ι, Effect T → (T*H).trace.re ≤ a) :
    (P*H).PosSemidef ∧ P*H=H*P := by
  obtain ⟨X,Y,Q,hs,hq,_,_,_,ho⟩ := jordan hh
  have h₁ := positivePairing hp.2 hs.hx
  have h₂ := positivePairing hp.1 hs.hy
  have h₃ : X.trace.re ≤ a := by
    obtain ⟨T,ht,he⟩ := ho.2
    exact he.symm.trans_le (hu _ ht)
  rw [hs.sub,mul_sub,trace_sub,Complex.sub_re] at hval
  have hb : ((1-P)*X).trace.re = 0 := by
    rw [sub_mul,one_mul,trace_sub,Complex.sub_re] at h₁ ⊢
    linarith
  have hz : (P*Y).trace.re = 0 := by
    rw [sub_mul,one_mul,trace_sub,Complex.sub_re] at h₁
    linarith
  have hpp' : (1-P)*(1-P) = 1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hpp,sub_self,sub_zero]
  have hpx := proj_annihilate hp.2 hpp' hs.hx hb
  rw [sub_mul,one_mul,sub_eq_zero] at hpx
  have he : P*H = X := by
    rw [hs.sub,mul_sub,proj_annihilate hp.1 hpp hs.hy hz,sub_zero,← hpx]
  have hps : (P*H).PosSemidef := by rw [he]; exact hs.hx
  refine ⟨hps,?_⟩
  have hsa : (P*H)ᴴ = P*H := hps.isHermitian
  rw [conjTranspose_mul,show Pᴴ = P from hp.1.isHermitian,show Hᴴ = H from hh] at hsa
  exact hsa.symm

theorem maximizing_projection {H : Op ι} {a : ℝ} (hh : H.IsHermitian)
    (ho : Optimum H a) : ∃ P : Op ι, Effect P ∧ P*P=P ∧ (P*H).trace.re = a := by
  obtain ⟨X,Y,P,hs,hp,hpp,hx,hy,he⟩ := jordan hh
  refine ⟨P,hp,hpp,?_⟩
  rw [← he.unique ho,hs.sub,mul_sub,hx,hy,sub_zero]

open Lean in
run_cmd do
  for n in #[``jordan,``equality_projection,``maximizing_projection] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact single-copy rigidity in terms of the two complementary projections. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment
open scoped Matrix MatrixOrder ComplexOrder

def middle (g δ t : ℝ) := δ+(1-δ)/(g+1)*(g-t)

theorem middle_bound {g δ t u v : ℝ} (hg : 1 < g) (hl : 1/g < t) (hr : t < g)
    (hf : u-g*v ≤ δ) (hb : (1-v)-g*(1-u) ≤ δ) :
    u-t*v ≤ middle g δ t ∧
    (u-t*v = middle g δ t ↔ u-g*v=δ ∧ (1-v)-g*(1-u)=δ) := by
  have hg0 : 0 < g := by linarith
  have hp : 0 < g^2-1 := by nlinarith
  have hp1 : 0 < g*t-1 := by linarith [(div_lt_iff₀ hg0).mp hl]
  have hp2 := sub_pos.mpr hr
  have h1 := mul_nonneg hp1.le (sub_nonneg.mpr hf)
  have h2 := mul_nonneg hp2.le (sub_nonneg.mpr hb)
  have he : (g^2-1)*(middle g δ t-(u-t*v)) =
      (g*t-1)*(δ-(u-g*v))+(g-t)*(δ-((1-v)-g*(1-u))) := by
    unfold middle
    field_simp
    ring
  constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ add_nonneg h1 h2) hp)
  constructor
  · intro ha
    rw [ha,sub_self,mul_zero] at he
    constructor
    · by_contra hn
      have := mul_pos hp1 (sub_pos.mpr (lt_of_le_of_ne hf hn))
      linarith
    · by_contra hn
      have := mul_pos hp2 (sub_pos.mpr (lt_of_le_of_ne hb hn))
      linarith
  · rintro ⟨ha,hb'⟩
    rw [ha,hb',sub_self,mul_zero,mul_zero,add_zero] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Experiment ι} {P : Op ι} {g δ t : ℝ}

def diff (X : Experiment ι) (t : ℝ) := X.r - (t : ℂ) • X.s

omit [Fintype ι] [DecidableEq ι] in
theorem diff_herm' {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    (A - (t : ℂ) • B).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [conjTranspose_sub,conjTranspose_smul,ha,hb]
  simp

omit [DecidableEq ι] in
theorem diff_herm (h : X.Valid) (t : ℝ) : (diff X t).IsHermitian :=
  diff_herm' h.1.1.isHermitian h.2.1.isHermitian t

omit [DecidableEq ι] in
theorem diff_value (X : Experiment ι) (P : Op ι) (t : ℝ) :
    (P*diff X t).trace.re = (P*X.r).trace.re-t*(P*X.s).trace.re := by
  simp [diff,mul_sub,mul_smul_comm,trace_sub,trace_smul]

theorem reverse_value (hv : X.Valid) (P : Op ι) (t : ℝ) :
    ((1-P)*diff X.swap t).trace.re =
      (1-(P*X.s).trace.re)-t*(1-(P*X.r).trace.re) := by
  rw [diff_value]
  simp [swap,sub_mul,trace_sub,hv.1.2,hv.2.2]

theorem effect_middle (h : Admissible X g δ) (hg : 1 < g) (hl : 1/g < t) (hr : t < g)
    (hp : Effect P) :
    (P*diff X t).trace.re ≤ middle g δ t ∧
    ((P*diff X t).trace.re = middle g δ t ↔
     (P*diff X g).trace.re = δ ∧ ((1-P)*diff X.swap g).trace.re = δ) := by
  have hf : (P*diff X g).trace.re ≤ δ := h.2.1 P hp
  have hb : ((1-P)*diff X.swap g).trace.re ≤ δ := h.2.2 _ (complement hp)
  rw [diff_value] at hf
  rw [reverse_value h.1] at hb
  rw [diff_value,diff_value,reverse_value h.1]
  exact middle_bound hg hl hr hf hb

theorem complement_proj (hp : P*P=P) : (1-P)*(1-P) = 1-P := by
  rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]

omit [DecidableEq ι] in
theorem comm_pair {R S : Op ι} (hg : 1 < g)
    (h₁ : P*(R-(g : ℂ) • S) = (R-(g : ℂ) • S)*P)
    (h₂ : P*(S-(g : ℂ) • R) = (S-(g : ℂ) • R)*P) : P*R=R*P := by
  rw [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm] at h₁ h₂
  have he : (1-(g : ℂ)^2) • (P*R-R*P) = 0 := by
    calc
      _ = (P*R-(g : ℂ) • (P*S) - (R*P-(g : ℂ) • (S*P))) +
          (g : ℂ) • (P*S-(g : ℂ) • (P*R) - (S*P-(g : ℂ) • (R*P))) := by module
      _ = 0 := by rw [h₁,h₂,sub_self,sub_self,smul_zero,add_zero]
  have hn : 1-(g : ℂ)^2 ≠ 0 := by exact_mod_cast (by nlinarith : 1-g^2 ≠ 0)
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hn)

def Rigid (X : Experiment ι) (g δ : ℝ) (P : Op ι) :=
  Effect P ∧ P*P=P ∧ P*X.r=X.r*P ∧ P*X.s=X.s*P ∧
    (P*diff X g).PosSemidef ∧ ((1-P)*diff X.swap g).PosSemidef ∧
    (P*diff X g).trace.re=δ ∧ ((1-P)*diff X.swap g).trace.re=δ

theorem rigidity (h : Admissible X g δ) (hg : 1 < g) (hl : 1/g < t) (hr : t < g) :
    Optimum (diff X t) (middle g δ t) ↔ ∃ P : Op ι, Rigid X g δ P := by
  constructor
  · intro ho
    obtain ⟨P,hp,hpp,he⟩ := maximizing_projection (diff_herm h.1 t) ho
    obtain ⟨hf,hb⟩ := (effect_middle h hg hl hr hp).2.mp he
    obtain ⟨h1,hc⟩ := equality_projection (diff_herm h.1 g) hp hpp hf h.2.1
    obtain ⟨h2,hd⟩ := equality_projection (diff_herm h.1.swap g)
      (complement hp) (complement_proj hpp) hb h.2.2
    rw [sub_mul,one_mul,mul_sub,mul_one,sub_right_inj] at hd
    exact ⟨P,hp,hpp,comm_pair hg hc hd,comm_pair hg hd hc,h1,h2,hf,hb⟩
  · rintro ⟨P,hp,_,_,_,_,_,hf,hb⟩
    exact ⟨fun T ht => (effect_middle h hg hl hr ht).1,P,hp,
      (effect_middle h hg hl hr hp).2.mpr ⟨hf,hb⟩⟩

open Lean in
run_cmd do
  for n in #[``rigidity,``effect_middle] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Measure-and-prepare representation from the four canonical letters. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment
open scoped Matrix MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Experiment ι} {P : Op ι} {g δ : ℝ}

omit [DecidableEq ι] in
theorem trace_ofReal {A : Op ι} (ha : A.PosSemidef) : (A.trace.re : ℂ) = A.trace := by
  exact Complex.ext rfl (Complex.le_def.mp ha.trace_nonneg).2

omit [DecidableEq ι] in
theorem normalize {A B : Op ι} (ha : A.PosSemidef) (hb : State B)
    {x : ℝ} (hx : A.trace.re = x) : ∃ V : Op ι, State V ∧ (x : ℂ) • V = A := by
  subst x
  by_cases h : A.trace.re = 0
  · exact ⟨B,hb,by rw [h,Complex.ofReal_zero,zero_smul]; exact (tr_zero ha h).symm⟩
  have h0 : 0 ≤ A.trace.re := (Complex.le_def.mp ha.trace_nonneg).1
  have hp : (0 : ℂ) ≤ A.trace.re := by exact_mod_cast h0
  have hn : (A.trace.re : ℂ) ≠ 0 := by exact_mod_cast h
  refine ⟨_,⟨ha.smul (inv_nonneg.mpr hp),?_⟩,?_⟩
  · rw [trace_smul,smul_eq_mul,← trace_ofReal ha,Complex.ofReal_re,inv_mul_cancel₀ hn]
  · rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

omit [DecidableEq ι] in
theorem block_positive {A : Op ι} (hp : P.PosSemidef) (hpp : P*P=P)
    (ha : A.PosSemidef) (he : P*A=A*P) : (P*A).PosSemidef := by
  have h := ha.mul_mul_conjTranspose_same P
  rwa [show Pᴴ = P from hp.isHermitian,he,Matrix.mul_assoc,hpp,← he] at h

def prepare {α : Type} [Fintype α] (K : α → Op ι) (p : α → ℝ) :=
  ∑ i, (p i : ℂ) • K i

def Prepared (X : Experiment ι) (g δ : ℝ) :=
  ∃ K : Fin 4 → Op ι, (∀ i, State (K i)) ∧ X.r = prepare K (canon g δ) ∧
    X.s = prepare K (fun i => canon g δ i.rev)

theorem Rigid.prepared (h : Rigid X g δ P) (hv : X.Valid) (hg : 1 < g) :
    Prepared X g δ := by
  obtain ⟨hp,hpp,hr,hs,hx,hy,hf,hb⟩ := h
  have he : (1-P)*X.r = X.r*(1-P) := by rw [sub_mul,one_mul,mul_sub,mul_one,hr]
  have hu := block_positive hp.1 hpp hv.2.1 hs
  have hw := block_positive hp.2 (complement_proj hpp) hv.1.1 he
  let c := (1-δ)/(1+g)
  have hc : (P*X.s).trace.re = c ∧ ((1-P)*X.r).trace.re = c := by
    rw [diff_value] at hf
    rw [reverse_value hv] at hb
    rw [sub_mul,one_mul,trace_sub,Complex.sub_re,hv.1.2,Complex.one_re]
    let u := (P*X.r).trace.re
    let v := (P*X.s).trace.re
    have h₁ : u-g*v=δ := hf
    have h₂ : (1-v)-g*(1-u)=δ := hb
    have heq : (g-1)*(u+v-1)=0 := by linarith
    have h3 := (mul_eq_zero.mp heq).resolve_left (sub_pos.mpr hg).ne'
    change v=c ∧ 1-u=c
    have h4 : v=c := by unfold c; rw [eq_div_iff (by linarith : 1+g ≠ 0)]; linarith
    exact ⟨h4,by linarith⟩
  obtain ⟨A,hA,eA⟩ := normalize hx hv.1 hf
  obtain ⟨B,hB,eB⟩ := normalize hu hv.1 hc.1
  obtain ⟨C,hC,eC⟩ := normalize hw hv.1 hc.2
  obtain ⟨D,hD,eD⟩ := normalize hy hv.1 hb
  refine ⟨![A,B,C,D],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  · norm_num [prepare,canon,Fin.sum_univ_succ]
    simp only [← Complex.coe_smul, Complex.ofReal_mul]
    change X.r = (δ : ℂ) • A + (((g : ℂ)*(c : ℂ)) • B + (c : ℂ) • C)
    rw [eA,← smul_smul,eB,eC,diff,mul_sub,mul_smul_comm,sub_mul,one_mul]
    abel
  · norm_num [prepare,canon,Fin.sum_univ_succ,Fin.rev]
    simp only [← Complex.coe_smul, Complex.ofReal_mul]
    change X.s = (c : ℂ) • B + (((g : ℂ)*(c : ℂ)) • C + (δ : ℂ) • D)
    rw [eB,← smul_smul,eC,eD,diff,swap,mul_sub,mul_smul_comm]
    simp only [sub_mul,one_mul]
    abel

open Lean in
run_cmd do
  for n in #[``Rigid.prepared,``normalize] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Products of finite state-preparation channels. The local dimensions may differ. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α] {κ : α → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

def many (X : ∀ i, Op (κ i)) : Op (∀ i, κ i) :=
  of fun a b => ∏ i, X i (a i) (b i)

omit [∀ i, DecidableEq (κ i)] in
theorem many_trace (X : ∀ i, Op (κ i)) : (many X).trace = ∏ i, (X i).trace := by
  exact (Fintype.prod_sum (κ := κ) (fun i j => X i j j)).symm

omit [∀ i, DecidableEq (κ i)] in
theorem many_mul (X Y : ∀ i, Op (κ i)) : many X * many Y = many (fun i => X i * Y i) := by
  ext a b
  simp only [many,of_apply,Matrix.mul_apply,prod_mul_distrib,Fintype.prod_sum (κ := κ)]

omit [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)] [DecidableEq α] in
theorem many_star (X : ∀ i, Op (κ i)) : (many X)ᴴ = many (fun i => (X i)ᴴ) := by
  ext a b
  simp [many]

theorem many_psd {X : ∀ i, Op (κ i)} (h : ∀ i, (X i).PosSemidef) : (many X).PosSemidef := by
  let D := fun i => CFC.sqrt (X i)
  have hd : (fun i => (D i)ᴴ * D i) = X := by
    funext i
    rw [show (D i)ᴴ = D i from (CFC.sqrt_nonneg (X i)).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self _ (h i).nonneg
  have he := posSemidef_conjTranspose_mul_self (many D)
  rwa [many_star,many_mul,hd] at he

theorem many_state {X : ∀ i, Op (κ i)} (h : ∀ i, State (X i)) : State (many X) := by
  refine ⟨many_psd (fun i => (h i).1),?_⟩
  rw [many_trace]
  exact prod_eq_one (fun i _ => (h i).2)

theorem many_mono {X Y : ∀ i, Op (κ i)} (hx : ∀ i, (X i).PosSemidef)
    (hy : ∀ i, (Y i-X i).PosSemidef) : (many Y-many X).PosSemidef := by
  let Z := fun (S : Finset α) (i : α) => if i ∈ S then Y i else X i
  have hz (S : Finset α) : (many (Z S)-many X).PosSemidef := by
    induction S using Finset.induction_on with
    | empty =>
      have h : Z ∅ = X := by funext i; simp [Z]
      rw [h,sub_self]
      exact PosSemidef.zero
    | @insert j S hj ih =>
      let D := fun i => if i = j then Y i-X i else Z S i
      have hd : (many D).PosSemidef := by
        apply many_psd
        intro i
        unfold D Z
        split
        · exact hy i
        split
        · simpa using (hy i).add (hx i)
        · exact hx i
      have he : many (Z (insert j S))-many (Z S) = many D := by
        ext a b
        simp only [many,of_apply,Matrix.sub_apply]
        have h₁ : ∏ i ∈ univ.erase j, (Z (insert j S) i) (a i) (b i) =
            ∏ i ∈ univ.erase j, (Z S i) (a i) (b i) := by
          apply prod_congr rfl
          intro i hi
          simp [Z,(mem_erase.mp hi).1]
        have h₂ : ∏ i ∈ univ.erase j, D i (a i) (b i) =
            ∏ i ∈ univ.erase j, (Z S i) (a i) (b i) := by
          apply prod_congr rfl
          intro i hi
          simp [D,(mem_erase.mp hi).1]
        rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ _ (mem_univ j),
          ← mul_prod_erase univ _ (mem_univ j),h₁,h₂]
        simp [D,Z,hj,sub_mul]
      rw [← he] at hd
      simpa using hd.add ih
  simpa [Z] using hz univ

variable {β : Type} [Fintype β]

omit [∀ i, DecidableEq (κ i)] [∀ i, Fintype (κ i)] in
theorem many_prepare (K : ∀ i, β → Op (κ i)) (p : α → β → ℝ) :
    many (fun i => prepare (K i) (p i)) =
    prepare (fun v : α → β => many (fun i => K i (v i))) (fun v => ∏ i, p i (v i)) := by
  ext a b
  simp only [many,prepare,of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Fintype.prod_sum (κ := fun _ : α => β),prod_mul_distrib,Complex.ofReal_prod]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prep_bound {K : β → Op ι} (hk : ∀ i, State (K i)) (p q : β → ℝ) (t : ℝ)
    {T : Op ι} (ht : Effect T) :
    (T*(prepare K p-(t : ℂ) • prepare K q)).trace.re ≤ ∑ i, max (p i-t*q i) 0 := by
  have he : prepare K p-(t : ℂ) • prepare K q =
      ∑ i, ((p i-t*q i : ℝ) : ℂ) • K i := by
    simp only [prepare,Finset.smul_sum,← Finset.sum_sub_distrib,Complex.ofReal_sub,
      Complex.ofReal_mul,sub_smul,smul_smul]
  rw [he,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply sum_le_sum
  intro i _
  rw [mul_smul_comm,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  obtain ⟨h0,h1⟩ := test_bounds ht (hk i)
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) h0).trans
    (mul_le_of_le_one_right (le_max_right _ _) h1)

def classicalPower (g δ t : ℝ) (k : ℕ) :=
  ∑ v : Fin k → Fin 4, max ((∏ i, canon g δ (v i))-t*(∏ i, canon g δ (v i).rev)) 0

set_option maxHeartbeats 800000 in
theorem Prepared.all_copies {X : Experiment ι} {g δ : ℝ} (h : Prepared X g δ) (k : ℕ) (t : ℝ)
    {T : Op (Fin k → ι)} (ht : Effect T) :
    (T*(tensor k X.r-(t : ℂ) • tensor k X.s)).trace.re ≤ classicalPower g δ t k := by
  obtain ⟨K,hk,hr,hs⟩ := h
  let K' := fun (_ : Fin k) => K
  have h₁ : tensor k X.r = many (κ := fun _ : Fin k => ι)
      (fun i => prepare (K' i) (canon g δ)) := by rw [hr]; rfl
  have h₂ : tensor k X.s = many (κ := fun _ : Fin k => ι)
      (fun i => prepare (K' i) (fun j => canon g δ j.rev)) := by rw [hs]; rfl
  rw [h₁,h₂,many_prepare,many_prepare]
  exact prep_bound (K := fun v : Fin k → Fin 4 => many (κ := fun _ : Fin k => ι) (fun i => K (v i)))
    (fun v => many_state (fun i => hk (v i))) (fun v => ∏ i, canon g δ (v i))
    (fun v => ∏ i, canon g δ (v i).rev) t ht

theorem strict_interior {X : Experiment ι} {g δ t : ℝ} (h : Admissible X g δ)
    (hg : 1 < g) (hl : 1/g < t) (hr : t < g) {k : ℕ} {b : ℝ}
    {T : Op (Fin k → ι)} (ht : Effect T)
    (hgap : classicalPower g δ b k < (T*(tensor k X.r-(b : ℂ) • tensor k X.s)).trace.re)
    {x : ℝ} (ho : Optimum (diff X t) x) : x < middle g δ t := by
  obtain ⟨P,hp,he⟩ := ho.2
  apply lt_of_le_of_ne (he.symm.trans_le (effect_middle h hg hl hr hp).1)
  intro hx
  rw [hx] at ho
  obtain ⟨Q,hq⟩ := (rigidity h hg hl hr).mp ho
  exact not_lt.mpr ((hq.prepared h.1 hg).all_copies k b ht) hgap

open Lean in
run_cmd do
  for n in #[``strict_interior,``many_mono,``many_prepare,``Prepared.all_copies] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Complete positivity and trace preservation with arbitrary finite side information. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def channel (K : β → Op ι) (A : Op β) := ∑ i, A i i • K i

def extended (K : β → Op ι) (A : Op (α × β)) :=
  ∑ i, A.submatrix (fun j => (j,i)) (fun j => (j,i)) ⊗ₖ K i

omit [Fintype α] [Fintype ι] in
theorem block_identity (K : β → Op ι) (A : Op (α × β)) (a b : α) :
    (extended K A).submatrix (fun i => (a,i)) (fun j => (b,j)) =
    channel K (A.submatrix (fun i => (a,i)) (fun j => (b,j))) := by
  ext i j
  simp [extended,channel,Matrix.sum_apply]

theorem cptp {K : β → Op ι} (hk : ∀ i, State (K i)) (A : Op (α × β)) :
    (A.PosSemidef → (extended K A).PosSemidef) ∧ (extended K A).trace = A.trace := by
  constructor
  · intro ha
    exact posSemidef_sum _ fun i _ => (ha.submatrix _).kronecker (hk i).1
  · unfold extended
    rw [trace_sum]
    simp only [trace_kronecker,fun i => (hk i).2,mul_one]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Fintype.sum_prod_type]
    exact Finset.sum_comm

theorem Prepared.channel_image {X : Experiment ι} {g δ : ℝ} (h : Prepared X g δ) :
    ∃ K : Fin 4 → Op ι, (∀ i, State (K i)) ∧
      X.r = channel K (diagonal fun i => (canon g δ i : ℂ)) ∧
      X.s = channel K (diagonal fun i => (canon g δ i.rev : ℂ)) := by
  obtain ⟨K,hk,hr,hs⟩ := h
  refine ⟨K,hk,?_,?_⟩ <;> simp [hr,hs,prepare,channel]

open Lean in
run_cmd do
  for n in #[``Prepared.channel_image, ``block_identity, ``cptp] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
