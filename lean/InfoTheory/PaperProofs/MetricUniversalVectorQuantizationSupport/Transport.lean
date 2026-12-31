module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Plane
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.LastPacket
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Bisection

@[expose] public section
noncomputable section

/-! ## Transport -/

/-! ## Transport -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot
variable {n k l B K M t D H : ℕ} {e L R X δ η d Y : ℝ}

namespace Encode.Chain
variable (J : Chain n k l K) [NeZero M] [NeZero H] [NeZero D]
  (A : Library M t n B) (Z : Bank H K D n) (u F : ℝ)

theorem tape_image (w : Vec n) :
    Tape.decode A Z J.P.mesh J.P.e J.P.b J.P.L (J.tape A Z u w) =
      w-Block.frame J.P.U.symm (J.z A u w) +
        read J.Q.le J.Q.mesh Z (J.Q.output Z (J.z A u w)) := by
  simp only [Tape.decode,tape,Plan.finite_read J.P.changes _ _ _ _ _ _ _ _ _ (show 0+t ≤ t by omega)]
  rw [J.mesh]
  congr 1
  rw [z,J.P.reconstruction]
  have hx (v : Vec n) : Block.frame J.P.U.symm (Block.frame J.P.U v) = v := by
    unfold Block.frame;simp
  rw [hx,sub_sub_cancel]

theorem measurable (J : Chain n k l K) :
    Measurable (J.reconstructed A Z u F) := by
  classical
  have hz := J.z_measurable A u
  have h : Measurable (fun w => Tape.decode A Z J.P.mesh J.P.e J.P.b J.P.L (J.tape A Z u w)) := by
    simp only [J.tape_image]
    exact (measurable_id.sub (show Measurable (fun w => Block.frame J.P.U.symm (J.z A u w))
      by unfold Block.frame;fun_prop)).add ((J.Q.output_measurable Z).comp hz)
  have he : J.reconstructed A Z u F = fun w =>
      if J.test A Z u F w then Tape.decode A Z J.P.mesh J.P.e J.P.b J.P.L (J.tape A Z u w)
        else 0 := by
    ext w i
    by_cases hw : J.test A Z u F w <;> simp [reconstructed,encode,hw,lookup]
  rw [he]
  exact Measurable.ite (J.measurable_test A Z u F) h measurable_const

end Encode.Chain

namespace Jacobi

theorem additive_margin (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 < e)
    (hu : e ≤ η/24) (hη : η ≤ 1) (hy : Y ≤ η/8)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ e) :
    (1+3*e)*((1+a)*Real.exp (-0)*((1-η/8)*d+η/8))+Y ≤
      ((1-a)*(1-η/8))*(d+η) := by
  have hp : 0 < η := by linarith
  have hf : (1+3*e)*(1+a) ≤ 1+η/4 := by nlinarith
  have hg : 1-3*η/16 ≤ (1-a)*(1-η/8) := by nlinarith
  have hx : 0 ≤ (1-η/8)*d+η/8 := add_nonneg
    (mul_nonneg (by linarith) hd) (by positivity)
  have hx' : (1-η/8)*d+η/8 ≤ 1 := by nlinarith
  rw [neg_zero,Real.exp_zero,mul_one,←mul_assoc]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hf hx) hy)
    (le_trans ?_ (mul_le_mul_of_nonneg_right hg (by linarith)))
  nlinarith [mul_le_mul_of_nonneg_left hx' hp.le]

theorem exact_margin (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 < e) (hu : e ≤ 1/20)
    (hr : 1+24*e ≤ Real.exp R) (hδ : 0 ≤ δ) (hδ' : δ ≤ e/4*d) (hy : Y ≤ e*d)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ e) :
    (1+3*e)*((1+a)*Real.exp (-R)*((1-δ)*d+δ))+Y ≤ ((1-a)*(1-δ))*d := by
  have hm : δ ≤ e := by nlinarith
  have h₁ : (1+3*e)*(1+a)*(1+e) ≤ 1+6*e := by
    nlinarith [mul_le_mul_of_nonneg_left ha' (show 0 ≤ (1+3*e)*(1+e) by positivity),
      mul_le_mul_of_nonneg_left hu (sq_nonneg e)]
  have h₂ : 1+6*e ≤ (1-3*e)*Real.exp R := by
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-3*e by linarith)]
  have h₃ : (1+3*e)*(1+a)*(1+e)*Real.exp (-R) ≤ 1-3*e := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    exact h₁.trans h₂
  have h₄ : 1-2*e ≤ (1-a)*(1-δ) := by nlinarith
  have h₅ : (1-δ)*d+δ ≤ (1+e)*d := by nlinarith
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₅ (by positivity)) (by positivity)) hy)
    (le_trans ?_ (mul_le_mul_of_nonneg_right h₄ hd))
  linarith [mul_le_mul_of_nonneg_right h₃ hd]

theorem exact_fallback (he : 0 < e) (hL : 0 < L) (hR : R ≤ L) :
    ∀ᶠ n : ℕ in atTop, 6*Real.exp (-(5*n*L)) ≤ e*Real.exp (-(n*R)) := by
  filter_upwards [large (6/(e*L))] with n hn
  have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)] at hn
  have hh : 6 ≤ e*Real.exp (5*n*L-n*R) := by
    have hx : n*L ≤ 5*(n:ℝ)*L-n*R := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (5*n*L-n*R)) he.le,
      mul_le_mul_of_nonneg_left hx he.le]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←Real.exp_add]
  congr 2;ring

end Jacobi
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Design -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot Encode Sections Schedule Jacobi
variable {n N M H : ℕ} {L e δ X C R T : ℝ} {mesh : Bool}

abbrev Dictionaries (n M H : ℕ) (L e : ℝ) := Early M n L e × Late H n e
abbrev Message (n M H : ℕ) (L e : ℝ) :=
  Stream.Msg M (pool L e n) (Sections.first n) (Sections.count e n) (last n) H

structure Design (n N : ℕ) [NeZero n] (L e δ X : ℝ) (mesh : Bool) where
  G : Jacobi.Covers δ X n
  Q : G.S → Service n δ L e N mesh
  data : ∀ i, (Q i).I = G.input i

variable [NeZero n]

theorem design (h : Schedule.Large L e X n) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hx : Sections.mass (8*δ) n ≤ X) (N : ℕ) (mesh : Bool) : Nonempty (Design n N L e δ X mesh) := by
  obtain ⟨G⟩ := Jacobi.cover (n:=n) hd hu hx
  choose Q hQ using fun i => service h (G.input i) N mesh
  exact ⟨⟨G,Q,hQ⟩⟩

namespace Design
variable (P : Design n N L e δ X mesh) (z : Dictionaries n M H L e)
  (F : P.G.S → ℝ) (V : View n)

def serve (V : View n) := P.Q (P.G.address V)
def cut (V : View n) := F (P.G.address V)

theorem parameters : (P.serve V).J.P.x = (P.G.input (P.G.address V)).A.x ∧
    (P.serve V).J.P.U = (P.G.input (P.G.address V)).U := by
  rw [←(P.serve V).J.metric,(P.serve V).runs.data,(P.serve V).runs.rotation]
  unfold serve;rw [P.data];exact ⟨rfl,rfl⟩

theorem price (h : Schedule.Large L e X n) (hd : 0 < δ) (hu : δ ≤ 1/8)
    {a : ℝ} (hv : Oracle V.x a T) (hr : 0 ≤ R) (hl : (T+R)+optimum (T+R) ≤ L) :
    (P.serve V).J.P.target ≤ (1+1/(2*n))*Real.exp (-R)*((1-δ)*water V.x a+δ) := by
  have g := (P.serve V).runs
  obtain ⟨hs,hf,_⟩ := g.init h
  have hx : (P.serve V).J.Q.A = (P.G.input (P.G.address V)).A := by
    rw [g.data];unfold serve;rw [P.data]
  rw [hx] at hf
  rw [(g.price h).1,hx]
  exact Jacobi.transfer P.G V hd hu hv hr hs (hl.trans hf)

theorem conditions (h : Schedule.Large L e X n) (i : P.G.S) :
    0 < (P.Q i).J.P.e ∧ (∀ j, 0 ≤ (P.Q i).J.P.weights 0 j) ∧ Stage.avg (P.Q i).J.P.x ≤ 2 := by
  have g := (P.Q i).runs
  refine ⟨g.eps.symm ▸ h.pos,?_,?_⟩
  · rw [Plan.weights,←(P.Q i).J.metric]
    exact fun j => (Schedule.positive _ (g.init h).1.le j).le
  rw [Stage.avg,←(P.Q i).J.metric,div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  exact (P.Q i).J.Q.A.tr

variable [NeZero M] [NeZero H]
def message (w : Vec n) : Message n M H L e :=
  (P.serve V).J.encode z.1 z.2 (pad L e n) (P.cut F V) w

def recover (mesh : Bool) (z : Dictionaries n M H L e) (m : Message n M H L e) :=
  lookup z.1 z.2 mesh e (Real.log (Sections.first n)) L m

def reproduction (w : Vec n) := recover mesh z (P.message z F V w)

theorem decode (w : Vec n) :
    P.reproduction z F V w = (P.serve V).J.reconstructed z.1 z.2 (pad L e n) (P.cut F V) w := by
  have g := (P.serve V).runs
  unfold reproduction recover message Chain.reconstructed
  rw [g.grid,g.eps,g.first,g.goal]

def distortion (w : Vec n) := lossAt V.x V.U (w-P.reproduction z F V w)
def surrogate (w : Vec n) := (P.serve V).J.loss z.1 z.2 (pad L e n) (P.cut F V) w

theorem measurable : Measurable (P.reproduction z F V) := by
  rw [funext (P.decode z F V)]
  exact Chain.measurable _ _ _ _ _

theorem translate (hd : 0 < δ) (hu : δ ≤ 1/8)
    {ν : Measure (Vec n)} {d : ℝ}
    (hi : Integrable (P.surrogate z F V) ν)
    (hb : (∫ w, P.surrogate z F V w ∂ν) ≤ (1-1/(2*n))*(1-δ)*d) :
    Integrable (P.distortion z F V) ν ∧ (∫ w, P.distortion z F V w ∂ν) ≤ d := by
  let a := (1-1/(2*(n:ℝ)))*(1-δ)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have ha : 0 < a := mul_pos (by field_simp;linarith) (by linarith)
  have hh (w) : P.distortion z F V w ≤ P.surrogate z F V w / a := by
    rw [le_div_iff₀' ha,surrogate,Chain.loss,←P.decode,(P.parameters V).1,(P.parameters V).2]
    exact Jacobi.lower P.G V hd hu _
  have hh' : Measurable (P.distortion z F V) := by
    have hm := P.measurable z F V
    unfold distortion lossAt quad Block.frame;fun_prop
  have hm : Integrable (P.distortion z F V) ν :=
    (hi.div_const a).mono' hh'.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (show 0 ≤ P.distortion z F V w from nonneg_loss V.nonneg _ _)]
      exact hh w)
  refine ⟨hm,(integral_mono hm (hi.div_const _) hh).trans ?_⟩
  rw [integral_div,div_le_iff₀' ha]
  exact hb

end Design
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## OneBook -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot Encode Sections Schedule Jacobi
variable {n N M H : ℕ} {L e δ X V C R T : ℝ} {mesh : Bool}

def permission (L e C _X : ℝ) (n M H : ℕ) :=
  ∀ (p : Tape M (pool L e n) (Sections.first n) (Sections.count e n) (last n) H) (R : ℝ),
  p.legal n e C R → Stream.Charged L e (Real.log (Sections.first n)) n R p.length →
    ((Stream.send n C e (some p)).length:ℝ) ≤ n*(L/(2*(1-8*e)*Real.log 2)+e)

namespace Design
variable [NeZero n] [NeZero M] [NeZero H]
  (P : Design n N L e δ X mesh) (z : Dictionaries n M H L e) (F : P.G.S → ℝ)

def Shared (R : ℝ) := ∃ S : Finset (Vec n), (S.card:ℝ) ≤ (2:ℝ)^((n:ℝ)*R) ∧
  ∀ (W : View n) (w : Vec n), P.reproduction z F W w ∈ S

theorem shared (h : Schedule.Large L e X n) (hr : 1 ≤ (n:ℝ)*R)
    (hs : L/(2*(1-8*e)*Real.log 2)+e ≤ R)
    (ha : ∀ i, (P.Q i).J.Safe (F i) (pad L e n) C V (pool L e n))
    (hv : ∀ i, (P.Q i).J.Q.ready z.2) (hp : permission L e C X n M H) :
    P.Shared z F R := by
  obtain ⟨S,hs',hh⟩ := Stream.codebook z.1 z.2 mesh e (Real.log (Sections.first n)) L C ⌊n*R⌋₊
  refine ⟨S,?_,fun W w => ?_⟩
  · have hz := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (Nat.floor_le (show 0 ≤ (n:ℝ)*R by linarith))
    rw [Real.rpow_natCast] at hz
    exact le_trans (by exact_mod_cast hs') hz
  let i := P.G.address W
  unfold reproduction recover
  apply hh
  all_goals
    cases hx : P.message z F W w with
    | none => first | exact trivial | simp only [Stream.send,List.length_cons,List.length_nil,zero_add]; apply Nat.le_floor; simpa using hr
    | some p =>
      have hg := (P.Q i).runs
      obtain ⟨hu,hl,_⟩ := Chain.legal (ha i) (hv i) (w:=w) (A:=z.1) (p:=p) hx
      rw [hg.eps] at hu
      first
      | exact ⟨_,hu⟩
      | apply Nat.le_floor
        exact (hp p _ hu (hl.symm ▸ (hg.charged h).1)).trans
          (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))

variable {I : Type} {ν : I → Measure (Vec n)} [∀ i, IsProbabilityMeasure (ν i)]

theorem additive (h : Schedule.Large L e X n) (hr : Room L e (Runs.lastCap L δ) δ n)
    (hd : 0 < δ) (hu : δ ≤ 1/8) (he : e ≤ 8*δ/24) (hc : 3 ≤ C)
    (hs : accepted P.Q ν (2*Real.log n) z)
    (hp : ∀ i, Isotropic (ν i) C) (hY : 5*C/n ≤ δ)
    (ha : T+optimum T ≤ L) (i : I) (W : View n) {a : ℝ} (hx : Oracle W.x a T) :
    let d := P.distortion z (fun _ => n) W
    Integrable d (ν i) ∧ (∫ w, d w ∂ν i) ≤ water W.x a + 8*δ := by
  let r := P.G.address W
  let J := (P.Q r).J
  obtain ⟨j,hj⟩ := hs.1 r i
  have hg := (P.Q r).runs
  obtain ⟨h₁,h₂,h₃⟩ := P.conditions h r
  have hw := Chain.effective (hg.safe_add h hr) (hs.2 r) (A:=z.1) j
  obtain ⟨hi,hb⟩ := additive_expected (hp i) hc hx.dim h₁ J.spec h₂ h₃
    (hg.price h).2.1 hj hw
  refine P.translate z (fun _ => n) W hd hu hi (hb.trans ?_)
  rw [hg.eps]
  have hv := P.price W h hd hu hx (le_refl (0:ℝ)) (by simpa using ha)
  obtain ⟨hd',hu'⟩ := hx.bounds
  have he' := h.pos
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity)) _).trans ?_
  have ht : 1/(2*(n:ℝ)) ≤ e := le_trans
    (one_div_le_one_div_of_le hx.dim (by linarith [hx.dim])) hr.eps
  have hq := additive_margin ((Real.exp_pos _).le.trans hd')
    (hu'.trans (Real.exp_le_one_iff.mpr (by linarith [hx.budget]))) he' he
    (by linarith) (show 5*C/n ≤ 8*δ/8 by linarith) (by positivity) ht
  rw [show 8*δ/8=δ by ring] at hq
  exact hq

def exactF (i : P.G.S) := 40*n*(P.Q i).J.P.L*(P.Q i).J.P.target

theorem exact_cost (h : Schedule.Large L e X n) (hr : Room L e (1+100*L) δ n)
    (hd : 0 < δ) (hu : δ ≤ 1/8) (hδ : δ = minRegular T e n) (hR : 0 < R)
    (he : 1+24*e ≤ Real.exp R) (hY : 6*Real.exp (-(5*n*L)) ≤ e*Real.exp (-(n*T)))
    (hs : accepted P.Q (fun _ : Unit => law n) (20*n*L) z)
    (ha : (T+R)+optimum (T+R) ≤ L) (W : View n) {a : ℝ} (hx : Oracle W.x a T) :
    let d := P.distortion z P.exactF W
    Integrable d (law n) ∧ (∫ w, d w ∂law n) ≤ water W.x a := by
  let r := P.G.address W
  let J := (P.Q r).J
  obtain ⟨j,hj⟩ := hs.1 r ()
  have hg := (P.Q r).runs
  obtain ⟨h₁,h₂,h₃⟩ := P.conditions h r
  have hw := Chain.effective (hg.safe_zero h hr) (hs.2 r) (A:=z.1) j
  obtain ⟨hi,hb⟩ := exact_expected J.P.Lpos hx.dim (by rw [hg.goal];exact h.total_lower)
    h₁ J.spec h₂ h₃ (by rw [hg.goal];exact hj) hw
  refine P.translate z P.exactF W hd hu hi (hb.trans ?_)
  rw [hg.eps,hg.goal]
  have hv := P.price W h hd hu hx hR.le ha
  have he' := h.pos
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity)) _).trans ?_
  obtain ⟨hd',hu'⟩ := hx.bounds
  have ht : 1/(2*(n:ℝ)) ≤ e := le_trans
    (one_div_le_one_div_of_le hx.dim (by linarith [hx.dim])) hr.eps
  exact exact_margin ((Real.exp_pos _).le.trans hd')
    (hu'.trans (Real.exp_le_one_iff.mpr (by linarith [hx.budget]))) he' h.small he hd.le
    (by rw [hδ];exact mul_le_mul_of_nonneg_left hd' (by positivity))
    (hY.trans (mul_le_mul_of_nonneg_left hd' he'.le)) (by positivity) ht

end Design
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Campaign -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot Encode Sections Schedule Jacobi
variable {n N M H : ℕ} {L e δ X C R T V : ℝ} {mesh : Bool}

theorem small_counts (h : Schedule.Large L e X n)
    (hs : (codeBits n:ℝ)*entries L e n M H ≤ (n:ℝ)^5) :
    (M:ℝ) ≤ (n:ℝ)^5 ∧ (H:ℝ) ≤ (n:ℝ)^5 := by
  have hk : 1 ≤ Sections.count e n := by
    apply Nat.le_floor
    rw [Nat.cast_one,le_div_iff₀ h.pos]
    linarith [h.ranklow,h.small]
  have ht : 1 ≤ pool L e n := by unfold pool steps;omega
  have h₁ : 1 ≤ Sections.first n := NeZero.one_le
  have h₂ : 1 ≤ last n := NeZero.one_le
  have hn : 1 ≤ n := by exact_mod_cast (show 1 ≤ (n:ℝ) by linarith [h.dim])
  have hw : 1 ≤ codeBits n := by unfold codeBits;omega
  have hu : M ≤ M*pool L e n*Sections.first n :=
    (Nat.le_mul_of_pos_right _ ht).trans (Nat.le_mul_of_pos_right _ h₁)
  have hv : H ≤ H*Sections.count e n*last n :=
    (Nat.le_mul_of_pos_right _ hk).trans (Nat.le_mul_of_pos_right _ h₂)
  have hb : M+H ≤ codeBits n*entries L e n M H := by
    exact (Nat.add_le_add hu hv).trans ((Nat.le_mul_of_pos_left _ hn).trans
      (Nat.le_mul_of_pos_left _ hw))
  have hc : (M:ℝ)+H ≤ (n:ℝ)^5 := le_trans (by exact_mod_cast hb) hs
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) M,Nat.cast_nonneg (α:=ℝ) H]

theorem permissions (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {X : ℝ} {M H : ℕ},
      Schedule.Large L e X n → (codeBits n:ℝ)*entries L e n M H ≤ (n:ℝ)^5 →
      permission L e (a*(n:ℝ)^4) X n M H := by
  filter_upwards [Stream.bit_budget hL he hu (by linarith : 1 ≤ a+1),large 1,large (1/a)]
    with n hh hn ht
  intro X M H h hs p R hp hr
  obtain ⟨hm,hH⟩ := small_counts h hs
  have hl : 1 ≤ a*(n:ℝ)^4 := by
    rw [div_le_iff₀ ha] at ht
    exact le_trans (by linarith : 1 ≤ a*n)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide : 4 ≠ 0)) ha.le)
  exact hh h.toSized hm hH hl
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) p hp hr

structure Scheme (n N M H : ℕ) (L e δ X : ℝ) (mesh : Bool) where
  nz : NeZero n
  early : NeZero M
  late : NeZero H
  P : @Design n N nz L e δ X mesh
  F : P.G.S → ℝ
  cut_rule : F = (fun _ => (n:ℝ)) ∨ F = @Design.exactF n N L e δ X mesh nz P

namespace Scheme
variable (S : Scheme n N M H L e δ X mesh)

def Works {I : Type} (ν : I → Measure (Vec n)) (T R η : ℝ) (z : Dictionaries n M H L e) :=
  letI := S.nz
  letI := S.early
  letI := S.late
  S.P.Shared z S.F R ∧
    ∀ i (W : View n) a, Oracle W.x a T →
      Integrable (S.P.distortion z S.F W) (ν i) ∧
      (∫ w, S.P.distortion z S.F W w ∂ν i) ≤ water W.x a+η

end Scheme

theorem criterion (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {N M H : ℕ} [NeZero M] [NeZero H]
      {L δ X Y C V R c D A : ℝ} {mesh : Bool} (P : Design n N L e δ X mesh)
      (F : P.G.S → ℝ) {I : Type} [Fintype I] (ν : I → Measure (Vec n))
      [∀ i, IsProbabilityMeasure (ν i)],
      (Fintype.card I:ℝ) ≤ Real.exp (Y-X) → Schedule.Large L e X n →
      1 ≤ (n:ℝ)*R → L/(2*(1-8*e)*Real.log 2)+e ≤ R →
      (∀ i, (P.Q i).J.Safe (F i) (pad L e n) C V (pool L e n)) →
      permission L e C X n M H →
      Amplifies L e Y X D A c n M → 800*X ≤ H*e^3*Real.log (last n) →
      reliability n (Sections.first n) N e (Real.log (Sections.first n)) (Real.exp (-D)) mesh →
      (Schedule.draws M H n L e).real
        {z | ¬(P.Shared z F R ∧ accepted P.Q ν c z)} ≤ 2*Real.exp (-X) := by
  filter_upwards [simultaneous_books he hu] with n hn
  intro _ N M H _ _ L δ X Y C V R c D A mesh P F I iI ν iν hI h hr hs ha hp hM hH hN
  have hx : (Fintype.card P.G.S:ℝ) ≤ Real.exp X := by simpa using P.G.cardinal
  refine le_trans (measureReal_mono ?_) (hn P.Q ν hx hI hM hH hN)
  intro z hz hv
  exact hz ⟨P.shared z F h hr hs ha hv.2 hp,hv⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Additive -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot Encode Sections Schedule Jacobi
variable {n N M H : ℕ} {L e η C R T : ℝ}

theorem additive_scheme (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20)
    (hη : 0 < η) (hm : η ≤ 1) (he' : e ≤ η/24)
    (hT : T+optimum T ≤ L) (hR : 0 < R) (hb : L/(2*(1-8*e)*Real.log 2)+e ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 1/2 ≤ d → d ≤ 3 → ∀ mesh,
      ∃ S : Scheme n (Test.capped e n) (copies₁ L e (Sections.mass η n) d n) (copies₂ e (Sections.mass η n) n)
        L e (η/8) (Sections.mass η n) mesh,
      ∀ C : ℝ, 3 ≤ C → 5*C/n ≤ η/8 →
      ∀ {I : Type} [Fintype I] (ν : I → Measure (Vec n)) [∀ i, IsProbabilityMeasure (ν i)],
        (Fintype.card I:ℝ) ≤ Real.exp ((n:ℝ)^2) → (∀ i, Isotropic (ν i) C) →
        (Schedule.draws (copies₁ L e (Sections.mass η n) d n) (copies₂ e (Sections.mass η n) n) n L e).real
          {z | ¬S.Works ν T R η z} ≤ 2*Real.exp (-(Sections.mass η n)) := by
  let δ := η/8
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ 1/8 := by unfold δ;linarith
  have h₁ : 8*δ = η := by unfold δ;ring
  have hv : 1 ≤ Runs.lastCap L δ := by
    unfold Runs.lastCap Runs.floorD
    exact le_add_of_nonneg_right (by positivity)
  have hz : 0 < 80*L/(e*Runs.floorD L δ) := by unfold Runs.floorD;positivity
  filter_upwards [sufficient hL he hu hη hm,amplification hL he hu hη hm,
    criterion he hu,Encode.reliable he hu,room hL he hv,permissions hL he hu _ hz,
    description hL he hu hη hm (by norm_num : (0:ℝ)<2),large (1/R)]
    with n hn ha hh hr hV hp hw ht
  intro d h₀ h₃ mesh
  have h := hn.1
  have hpos : 0 < (n:ℝ) := by linarith [h.dim]
  let : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast hpos)⟩
  have hX : 0 < Sections.mass η n := hpos.trans_le h.growth
  have hpad := h.toSized.limits.1
  have hlog := Real.log_pos (by linarith [h.dim] : 1 < (n:ℝ))
  have hlast : 0 < Real.log (last n) := by linarith [h.large]
  have hd₀ : 0 < d := by linarith
  let m := copies₁ L e (Sections.mass η n) d n
  let q := copies₂ e (Sections.mass η n) n
  let : NeZero m := ⟨Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity))⟩
  let : NeZero q := ⟨Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity))⟩
  obtain ⟨P⟩ := design h hd hd' (by rw [h₁]) (Test.capped e n) mesh
  have hs : Room L e (Runs.lastCap L δ) δ n := hV δ (by
    have hx := Real.exp_le_one_iff.mpr (show -(n*L) ≤ (0:ℝ) by exact neg_nonpos.mpr (by positivity))
    nlinarith)
  have hh' : 1 ≤ n*R := by rw [div_le_iff₀ hR] at ht;exact ht
  have hq : 800*Sections.mass η n ≤ q*e^3*Real.log (last n) := by
    have hg := (div_le_iff₀ (by positivity : 0 < e^3*Real.log (last n))).mp
      (Nat.le_ceil (5000*Sections.mass η n/(e^3*Real.log (last n))))
    unfold q copies₂;linarith
  have ht' := hw.1 d h₀
  rw [show (3:ℝ)+2=↑(5:ℕ) by norm_num,Real.rpow_natCast] at ht'
  have hc := hp h ht'
  rw [show 80*L/(e*Runs.floorD L δ)*(n:ℝ)^4 = Runs.addCap n L e δ by
    unfold Runs.addCap;ring] at hc
  refine ⟨⟨inferInstance,inferInstance,inferInstance,P,fun _ => n,Or.inl rfl⟩,?_⟩
  intro C hC hY I iI ν iν hI hν
  have hi : (Fintype.card I:ℝ) ≤ Real.exp (Sections.mass η n + (n:ℝ)^2-Sections.mass η n) := by simpa using hI
  refine le_trans (measureReal_mono ?_) (hh P (fun _ => n) ν hi h hh' hb
    (fun i => (P.Q i).runs.safe_add h hs) hc (ha.1 d hd₀ h₃) hq (hr.1 mesh))
  intro z hz hg
  apply hz
  refine ⟨hg.1,fun i W a hW => ?_⟩
  have hw := P.additive z h hs hd hd' (by rw [h₁];exact he') hC hg.2 hν hY hT i W hW
  rw [h₁] at hw
  exact hw

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Exact -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot Encode Sections Schedule Jacobi
variable {L e T R d : ℝ}

theorem exact_scheme (hT : 0 < T) (hL : T < L) (he : 0 < e) (hu : e ≤ 1/20)
    (hd : 0 < d) (he' : 1+24*e ≤ Real.exp d)
    (ha : (T+d)+optimum (T+d) ≤ L) (hR : 0 < R) (hb : L/(2*(1-8*e)*Real.log 2)+e ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      ∃ S : Scheme n (Test.exactCap e n) (exact₁ L e n) (exact₂ L e n)
        L e (minRegular T e n) (zeroMass L n) false,
        (Schedule.draws (exact₁ L e n) (exact₂ L e n) n L e).real
          {z | ¬S.Works (fun _ : Unit => law n) T R 0 z} ≤ 2*Real.exp (-(zeroMass L n)) := by
  have hl := hT.trans hL
  filter_upwards [sufficient hl he hu zero_lt_one le_rfl,amplification hl he hu zero_lt_one le_rfl,
    criterion he hu,Encode.reliable he hu,room hl he (by linarith : 1 ≤ 1+100*L),
    permissions hl he hu (1000*L^2) (by positivity),
    description hl he hu zero_lt_one le_rfl zero_lt_one,large (1/R),exact_entropy hL he,
    exact_fallback he hl hL.le]
    with n hn hg hh hr hV hp hw ht hx hf
  have h := hn.2
  have hpos : 0 < (n:ℝ) := by linarith [h.dim]
  let : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast hpos)⟩
  have hpad := h.toSized.limits.1
  have hlast : 0 < Real.log (last n) := by linarith [h.large]
  have hfirst : 0 < (Sections.first n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let : NeZero (exact₁ L e n) := ⟨Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity))⟩
  let : NeZero (exact₂ L e n) := ⟨Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity))⟩
  let δ := minRegular T e n
  have hδ : 0 < δ := by unfold δ minRegular;positivity
  have hδ' : δ ≤ 1/8 := by
    have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ (n:ℝ)*T by positivity))
    unfold δ minRegular;nlinarith
  obtain ⟨P⟩ := design h hδ hδ' hx (Test.exactCap e n) false
  have hs := hV δ (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hL.le hpos.le))) (by positivity))
  have hh' : 1 ≤ n*R := by rw [div_le_iff₀ hR] at ht;exact ht
  have hq : 800*zeroMass L n ≤ exact₂ L e n*e^3*Real.log (last n) := by
    have hv := (div_le_iff₀ (by positivity : 0 < e^3*Real.log (last n))).mp
      (Nat.le_ceil (800*L*(n:ℝ)^3/(e^3*Real.log (last n))))
    unfold exact₂ zeroMass;linarith
  have ht' := hw.2.2
  rw [show (4:ℝ)+1=↑(5:ℕ) by norm_num,Real.rpow_natCast] at ht'
  have hc := hp h ht'
  rw [show 1000*L^2*(n:ℝ)^4 = 1000*(n:ℝ)^4*L^2 by ring] at hc
  refine ⟨⟨inferInstance,inferInstance,inferInstance,P,P.exactF,Or.inr rfl⟩,?_⟩
  have hi : (Fintype.card Unit:ℝ) ≤ Real.exp (zeroMass L n-zeroMass L n) := by simp
  refine le_trans (measureReal_mono ?_) (hh P P.exactF (fun _ : Unit => law n) hi h hh' hb
    (fun i => (P.Q i).runs.safe_zero h hs) hc hg.2 hq hr.2)
  intro z hz hv
  apply hz
  refine ⟨hv.1,fun _ W a hW => ?_⟩
  rw [add_zero]
  exact P.exact_cost z h hs hδ hδ' rfl hd he' hf hv.2 ha W hW

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Printed -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot Encode Sections Schedule Jacobi
variable {r η η' Δ e : ℝ}

def gross (r η : ℝ) := r + price r + η/8
def clockRate (r η : ℝ) := scale*gross r η

theorem gross_pos (hr : 0 < r) (hη : 0 < η) : 0 < gross r η := by
  have h : 0 < price r := div_pos (optimum_pos (mul_pos scale_pos hr)) scale_pos
  unfold gross;positivity

theorem clock (r η : ℝ) :
    clockRate r η = scale*r + optimum (scale*r) + scale*η/8 := by
  rw [clockRate,gross,price,mul_add,mul_add,mul_div_cancel₀ _ scale_pos.ne']
  ring

theorem gross_fit (r η : ℝ) {e : ℝ} (he : e ≤ 1/20) :
    clockRate r η/(2*(1-8*e)*Real.log 2) = gross r η/(1-8*e) := by
  have hh : 0 < 1-8*e := by linarith
  have hl : 0 < Real.log 2 := by linarith [logtwo]
  rw [clockRate,scale];field_simp

theorem printed_additive (hr : 0 < r) (hη : 0 < η) (hm : η ≤ 1)
    (he : 0 < e) (hu : e ≤ 1/20) (he' : e ≤ η/24)
    (hs : gross r η/(1-8*e)+e ≤ r+price r+η/2) :
    let L := clockRate r η
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 1/2 ≤ d → d ≤ 3 → ∀ mesh,
      ∃ S : Scheme n (Test.capped e n) (copies₁ L e (Sections.mass η n) d n) (copies₂ e (Sections.mass η n) n)
        L e (η/8) (Sections.mass η n) mesh,
      ∀ C : ℝ, 3 ≤ C → 5*C/n ≤ η/8 →
      ∀ {I : Type} [Fintype I] (ν : I → Measure (Vec n)) [∀ i, IsProbabilityMeasure (ν i)],
        (Fintype.card I:ℝ) ≤ Real.exp ((n:ℝ)^2) → (∀ i, Isotropic (ν i) C) →
        (Schedule.draws (copies₁ L e (Sections.mass η n) d n) (copies₂ e (Sections.mass η n) n) n L e).real
          {z | ¬S.Works ν (scale*r) (r+price r+η) η z} ≤ 2*Real.exp (-(Sections.mass η n)) := by
  have hl : 0 < clockRate r η := mul_pos scale_pos (gross_pos hr hη)
  have hp : 0 < price r := div_pos (optimum_pos (mul_pos scale_pos hr)) scale_pos
  have ht : scale*r+optimum (scale*r) ≤ clockRate r η := by
    rw [clock];exact le_add_of_nonneg_right (by have := scale_pos;positivity)
  exact additive_scheme hl he hu hη hm he' ht (by positivity : 0 < r+price r+η)
    (by rw [gross_fit r η hu];linarith)

theorem printed_exact (hr : 0 < r) (hη : 0 < η) (hd : 0 < Δ)
    (hq : r+Δ+price (r+Δ) ≤ r+price r+η/4)
    (ha : 0 < η') (hb : η' ≤ (2:ℝ)^(2*Δ)-1)
    (he : 0 < e) (hu : e ≤ 1/20) (he' : e ≤ η'/24)
    (hs : gross (r+Δ) η'/(1-8*e)+e ≤ r+Δ+price (r+Δ)+η/3) :
    let L := clockRate (r+Δ) η'
    ∀ᶠ n : ℕ in atTop,
      ∃ S : Scheme n (Test.exactCap e n) (exact₁ L e n) (exact₂ L e n)
        L e (minRegular (scale*r) e n) (zeroMass L n) false,
        (Schedule.draws (exact₁ L e n) (exact₂ L e n) n L e).real
          {z | ¬S.Works (fun _ : Unit => law n) (scale*r) (r+price r+η) 0 z}
          ≤ 2*Real.exp (-(zeroMass L n)) := by
  have hp : 0 < price r := div_pos (optimum_pos (mul_pos scale_pos hr)) scale_pos
  have ht := mul_pos scale_pos hr
  have hd' := mul_pos scale_pos hd
  have hu' := mul_pos scale_pos ha
  have hv := optimum_pos (mul_pos scale_pos (add_pos hr hd))
  have hl : scale*r < clockRate (r+Δ) η' := by
    rw [clock];linarith
  have hw : 1+24*e ≤ Real.exp (scale*Δ) := by
    rw [Real.rpow_def_of_pos (by norm_num),show Real.log 2*(2*Δ)=scale*Δ by unfold scale;ring] at hb
    linarith
  refine exact_scheme ht hl he hu hd' hw ?_ (by positivity : 0 < r+price r+η) ?_
  · rw [←mul_add,clock];linarith
  rw [gross_fit _ _ hu];linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## ExactTests -/

/-! ## ExactTests -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Stage.Pivot Schedule
variable {n B : ℕ} {s t d L e : ℝ}

/-- Products permit exact comparisons at every dynamic argument of the
rate bisections, including equality at a midpoint. -/
def det (A : Data n) (s : ℝ) := ∏ i, (1+s*A.x i)

theorem determinant (A : Data n) (hs : 0 ≤ s) :
    Real.exp (n*f A s) = det A s := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  rw [f,mul_div_cancel₀ _ hn.ne',Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Real.exp_log
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs (A.pos _).le))

theorem initial (A : Data n) (hs : 0 ≤ s) :
    f A s ≤ L ↔ det A s ≤ (Real.exp L)^n := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  rw [←determinant A hs,← Real.exp_nat_mul,Real.exp_le_exp,mul_le_mul_iff_right₀ hn]

theorem drop (A : Data n) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f A t ≤ f A s-d ↔ det A t*Real.exp (n*d) ≤ det A s := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  rw [←determinant A ht,←determinant A hs,←Real.exp_add,Real.exp_le_exp,
    ←mul_add,mul_le_mul_iff_right₀ hn,le_sub_iff_add_le]

theorem final (A : Data n) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f A s-f A t ≤ d ↔ det A s ≤ det A t*Real.exp (n*d) := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  rw [←determinant A ht,←determinant A hs,←Real.exp_add,Real.exp_le_exp,
    ←mul_add,mul_le_mul_iff_right₀ hn,sub_le_iff_le_add,add_comm]

theorem threshold (hn : 0 < (n:ℝ)) (e : ℝ) :
    Real.exp (n*Sections.step e n) =
      (Real.exp (2*(1-8*e)*Real.log 2))^⌈Real.sqrt (Real.log n)⌉₊ := by
  rw [Sections.step,mul_div_cancel₀ _ hn.ne',Sections.first,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow,←Real.exp_nat_mul]
  congr 1;ring

theorem exponent {x : ℝ} (hx : 0 < x) (m : ℤ) :
    m ≤ Stage.level x ↔ (2:ℝ)^m ≤ x := by
  rw [Stage.level,Int.le_floor,le_div_iff₀ (by linarith [logtwo]),
    ←Real.log_zpow,Real.log_le_log_iff (by positivity) hx]

theorem symbol {x a : ℝ} (ha : 0 < a) (hx : a ≤ x) (he : 0 < e) (q : ℕ) :
    q ≤ Stage.symbol e a x ↔ Stage.decode e a q ≤ x := by
  have hu := Real.log_pos (show 1 < 1+e/10 by linarith)
  have hl := Real.log_nonneg ((one_le_div ha).mpr hx)
  rw [Stage.symbol,Stage.decode,Nat.le_floor_iff (div_nonneg hl hu.le),
    le_div_iff₀ hu,←Real.log_pow,Real.log_le_log_iff (by positivity)
      (div_pos (ha.trans_le hx) ha),le_div_iff₀' ha]

theorem charge (v : Fin B → Bool) (N : ℕ) :
    (Finset.univ.filter fun i => v i ∧ Encode.earlier i v < N).card ≤ N := by
  let S := Finset.univ.filter fun i => v i ∧ Encode.earlier i v < N
  by_cases hs : S.Nonempty
  · let i := S.max' hs
    have hi := (Finset.mem_filter.mp (S.max'_mem hs)).2.2
    let T := (Finset.Iio i).filter fun j => v j
    have ht : S ⊆ insert i T := by
      intro j hj
      rcases (S.le_max' j hj).eq_or_lt with he|hl
      · exact Finset.mem_insert.mpr (Or.inl he)
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr hl,(Finset.mem_filter.mp hj).2.1⟩))
    exact (Finset.card_le_card ht).trans ((Finset.card_insert_le _ _).trans hi)
  change S.card ≤ N
  rw [Finset.not_nonempty_iff_eq_empty.mp hs];simp

theorem lazy_scan (v t : Fin B → Bool) (N : ℕ) :
    Encode.eligible v t N =
      (Finset.univ.filter fun i => v i ∧ Encode.earlier i v < N).filter fun i => t i := by
  ext i;simp [Encode.eligible];tauto

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Work -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Sections
variable {n M H N : ℕ} {L e δ η X d : ℝ}

/-- Loop sizes, up to absolute constants. The setup term covers comparisons
of entries, construction of the schedule and rank splitting. -/
def encoding (n N M H : ℕ) (L e δ : ℝ) : ℝ :=
  let k : ℝ := Sections.count e n
  (n:ℝ)^2*Jacobi.rounds n δ+n^4+
    M*(pool L e n:ℝ)*(n^2*((N:ℝ)+1)+n*(first n:ℝ)+(first n:ℝ)^2) +
    H*((n:ℝ)^2+k*n*last n+k^3)

def decoding (n : ℕ) (L e : ℝ) : ℝ :=
  (n:ℝ)*((pool L e n:ℝ)+Sections.count e n)

structure SizedWork (L e X : ℝ) (n : ℕ) : Prop extends Sized L e X n where
  dim' : (n:ℝ)^2 ≤ X
  cap : (pool L e n:ℝ) ≤ n
  top : (Sections.count e n:ℝ) ≤ Real.log n
  logarithm : (Real.log n)^3 * last n ≤ n
  bottom : 1 ≤ Real.log (last n)*e

theorem sized_work (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, SizedWork L e (Sections.mass η n) n ∧ SizedWork L e (zeroMass L n) n := by
  filter_upwards [eventually_sized hL he hu hη hη',root_limit.eventually
    (eventually_ge_atTop (4*L+5)),large (1/L),subpoly 1 3 zero_lt_one,
    root_limit.eventually (eventually_ge_atTop (2/e))] with n hs ht hl hk hf
  rw [Real.rpow_one,one_mul] at hk
  have hn : 1 ≤ (n:ℝ) := by linarith [hs.1.dim]
  have hp : 0 < (n:ℝ) := by linarith
  have hm : (n:ℝ)^2 ≤ Sections.mass η n := by
    apply le_mul_of_one_le_right (sq_nonneg _)
    rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hη]
    nlinarith [mul_le_mul_of_nonneg_left hη' (Real.exp_pos 1).le,Real.exp_one_lt_d9,
      show 1 ≤ (n:ℝ)^3 from one_le_pow₀ hn]
  have hz : (n:ℝ)^2 ≤ zeroMass L n := by
    rw [div_le_iff₀ hL] at hl
    unfold zeroMass;nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (n:ℝ))]
  have hc : (pool L e n:ℝ) ≤ n := by
    have hh := Encode.Stream.pool_bound hs.1
    nlinarith [mul_le_mul_of_nonneg_left (show 4*L+5 ≤ root n^2 by nlinarith)
      (Nat.cast_nonneg (α:=ℝ) (pool L e n))]
  have he' : 1 ≤ Real.log (last n)*e := by
    have hb := (scales hn hs.1.t).2.1
    rw [div_le_iff₀ he] at hf
    have h₂ : root n ≤ root n^3/2 := by
      nlinarith [hs.1.t,
        mul_le_mul_of_nonneg_right (hs.1.t) (sq_nonneg (root n)),mul_le_mul_of_nonneg_right (hs.1.t) (show 0 ≤ root n by linarith [hs.1.t])]
    nlinarith [mul_le_mul_of_nonneg_right (h₂.trans hb) he.le]
  have hq : (Sections.count e n:ℝ) ≤ Real.log n := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _) : 0 < (last n:ℝ)) hs.1.small₂
    linarith [hs.1.large,hs.1.schur']
  exact ⟨⟨hs.1,hm,hc,hq,hk,he'⟩,⟨hs.2,hz,hc,hq,hk,he'⟩⟩

theorem SizedWork.estimates (h : SizedWork L e X n) :
    1 ≤ Real.log n ∧ (pad L e n:ℝ) ≤ n ∧
    decoding n L e ≤ (4*L+6)*(n:ℝ)^2/Real.sqrt (Real.log n) ∧
    (Sections.count e n:ℝ)*last n ≤ n ∧ (Sections.count e n:ℝ)^3 ≤ n := by
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hw := h.logarithm
  have hm : 1 ≤ (last n:ℝ) := by
    unfold last;rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
  have hl : 1 ≤ Real.log n := by
    rw [←(Sections.identities hn).2.2]
    exact one_le_pow₀ (by linarith [h.t])
  have hx : (Real.log n)^3 ≤ (n:ℝ) := (le_mul_of_one_le_right (by positivity) hm).trans hw
  refine ⟨hl,le_trans ?_ h.cap,?_,?_,(pow_le_pow_left₀ (Nat.cast_nonneg _) h.top 3).trans hx⟩
  · exact_mod_cast Nat.le_add_left (pad L e n) (steps L e n)
  · have ht := Encode.Stream.pool_bound h.toSized
    have hs : (Sections.count e n:ℝ)*root n^2 ≤ (n:ℝ) := by
      refine le_trans (mul_le_mul h.top ?_ (sq_nonneg _) (by linarith))
        ((le_of_eq (show Real.log n*(Real.log n)^2=(Real.log n)^3 by ring)).trans hx)
      rw [(Sections.identities hn).1]
      exact (show √(Real.log n) ≤ Real.log n from Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩).trans (le_self_pow₀ hl (by decide : 2≠0))
    rw [decoding,←(Sections.identities hn).1,le_div_iff₀ (by nlinarith [h.t])]
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) n)]
  exact (mul_le_mul_of_nonneg_right
    (h.top.trans (le_self_pow₀ hl (by decide : 3 ≠ 0))) (Nat.cast_nonneg _)).trans hw

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## BoundWork -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Sections
variable {n M H N : ℕ} {L e δ η X d : ℝ}

theorem additive_copies (h : SizedWork L e X n) (hd : 1/2 ≤ d) :
    (copies₁ L e X d n:ℝ)*pool L e n*((Test.capped e n:ℝ)+1) ≤ 200*X/e^2 := by
  obtain ⟨hl,hp,_⟩ := h.estimates
  have hs := h.toSized.limits.1
  have he := h.pos
  have ht := h.cap
  have hh : 0 < Real.log n := by linarith
  have hd' : 0 < d := by linarith
  have hn : 0 < (n:ℝ) := by linarith [h.dim]
  have hx := h.dim'
  have hy : 0 ≤ X := le_trans (sq_nonneg _) hx
  have hq : (pad L e n:ℝ)*Real.log n ≤ X :=
    (mul_le_mul hp ((Real.log_le_sub_one_of_pos hn).trans (by linarith)) hh.le hn.le).trans
      ((sq _).ge.trans hx)
  have hm : (copies₁ L e X d n:ℝ)*pad L e n*Real.log n ≤ 3*X := by
    have hh' := Nat.ceil_lt_add_one (show 0 ≤ X/(d*pad L e n*Real.log n) by positivity)
    have hi := (div_le_div_of_nonneg_left hy (show 0 < 1/2*pad L e n*Real.log n by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hs.le) hh.le))
    have hz := hh'.trans_le (add_le_add_left hi 1)
    rw [←sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hz
    unfold copies₁;linarith
  have hc : ((Test.capped e n:ℝ)+1)*e ≤ 32*Real.log n := by
    have hh' := Nat.ceil_lt_add_one (show 0 ≤ 30*Real.log n/e by positivity)
    rw [←sub_lt_iff_lt_add,lt_div_iff₀ he] at hh'
    unfold Test.capped;linarith [h.small]
  rw [le_div_iff₀ (by positivity)]
  have ht' := h.toSized.limits.2.2.1
  have hb := mul_le_mul ht' hc (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (copies₁ L e X d n))]

theorem exact_copies (h : SizedWork L e (zeroMass L n) n) :
    (exact₁ L e n:ℝ)*pool L e n*((Test.exactCap e n:ℝ)+1) ≤ 200*zeroMass L n/e^2 := by
  let b := (first n:ℝ)^(e/2)
  have hs := h.toSized.limits.1
  have he := h.pos
  have hl := h.Lpos
  have ht : 1 ≤ (first n:ℝ) := by
    unfold first;rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
  have hb : 1 ≤ b := Real.one_le_rpow ht (by positivity)
  have hp : 0 < b := by linarith
  have hv : b ≤ (n:ℝ) := (Real.rpow_le_self_of_one_le ht
    (by linarith [h.small])).trans h.small₁
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hw : e*pad L e n*b ≤ zeroMass L n :=
    (mul_le_mul ((mul_le_of_le_one_left hs.le (by linarith [h.small])).trans h.estimates.2.1)
      hv hp.le (by positivity)).trans ((sq _).ge.trans h.dim')
  have hm := Nat.ceil_lt_add_one (show 0 ≤ 12*L*(n:ℝ)^3/(e*pad L e n*b) by positivity)
  rw [←sub_lt_iff_lt_add,lt_div_iff₀ (by positivity)] at hm
  have hm' : (exact₁ L e n:ℝ)*e*pad L e n*b ≤ 13*zeroMass L n := by
    unfold exact₁ zeroMass;unfold zeroMass at hw;unfold b at *;linarith
  have hc : (Test.exactCap e n:ℝ)+1 ≤ 3*b := by
    change (⌈b⌉₊:ℝ)+1 ≤ _
    linarith [Nat.ceil_lt_add_one hp.le]
  have hk := mul_le_mul h.toSized.limits.2.2.1 hc (by positivity) (by positivity)
  have hz := mul_le_mul_of_nonneg_left hk (show 0 ≤ (exact₁ L e n:ℝ)*e by positivity)
  rw [le_div_iff₀ (by positivity)]
  linarith [h.dim',sq_nonneg (n:ℝ)]

theorem late_copies (h : SizedWork L e X n)
    (hh : (H:ℝ) ≤ 5000*X/(e^3*Real.log (last n))+1) :
    (H:ℝ) ≤ 5001*X/e^2 := by
  have hu := h.small
  have he := h.pos
  have hl : 0 < Real.log (last n) := by linarith [h.large]
  have hn : 1 ≤ X := by linarith [h.dim,h.growth]
  have ht : e^2 ≤ e^3*Real.log (last n) := by
    nlinarith [mul_le_mul_of_nonneg_left h.bottom (sq_nonneg e)]
  refine hh.trans ((add_le_add_left
    (div_le_div_of_nonneg_left (by linarith) (by positivity) ht) _).trans ?_)
  field_simp;nlinarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Runtime -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Sections
variable {n M H N : ℕ} {L e δ η X d : ℝ}

theorem steps_bound (hn : 1 ≤ (n:ℝ)) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hx : Sections.mass (8*δ) n ≤ X) (hw : 1 ≤ X) :
    (Jacobi.rounds n δ:ℝ) ≤ 4*X := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 1 ≤ 64*(n:ℝ)^8/δ^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show 1 ≤ (n:ℝ)^8 from one_le_pow₀ hn]
  have hl : Real.log (64*(n:ℝ)^8/δ^2) ≤ 3*Real.log (128*(n:ℝ)^3/(8*δ)) := by
    rw [show 128*(n:ℝ)^3/(8*δ) = 16*n^3/δ by ring]
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,show (64:ℝ)=2^6 by norm_num,
      show (16:ℝ)=2^4 by norm_num,Real.log_pow,Real.log_pow]
    norm_num
    linarith [Real.log_nonneg hn,Real.log_nonpos hd.le (by linarith),Stage.Pivot.logtwo]
  unfold Sections.mass at hx
  unfold Jacobi.rounds
  refine (Nat.ceil_lt_add_one (mul_nonneg (sq_nonneg _) (Real.log_nonneg hm))).le.trans ?_
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]

theorem runtime (h : SizedWork L e X n) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (hx : Sections.mass (8*δ) n ≤ X)
    (hm : (M:ℝ)*pool L e n*((N:ℝ)+1) ≤ 200*X/e^2)
    (hh : (H:ℝ) ≤ 5001*X/e^2) :
    encoding n N M H L e δ ≤ 16000*(n:ℝ)^2*X/e^2 := by
  have he := h.pos
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 1 ≤ X := hn.trans h.growth
  have hr := steps_bound hn hd hu hx ht
  have hw : (n:ℝ)^2*X ≤ (n:ℝ)^2*X/e^2 := le_div_self (by positivity) (by positivity) (by nlinarith [h.small])
  have ha : (n:ℝ)^2*((N:ℝ)+1)+n*(first n:ℝ)+(first n:ℝ)^2 ≤
      ((N:ℝ)+1)*(3*(n:ℝ)^2) := by
    nlinarith [h.small₁,Nat.cast_nonneg (α:=ℝ) (first n),mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (n:ℝ))]
  have hb : (n:ℝ)^2+(Sections.count e n:ℝ)*n*last n+(Sections.count e n:ℝ)^3 ≤
      3*(n:ℝ)^2 := by
    obtain ⟨hi,hj⟩ := h.estimates.2.2.2
    nlinarith [mul_le_mul_of_nonneg_right hi hp.le]
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ (M:ℝ)*pool L e n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) H)
  have h₃ := mul_le_mul_of_nonneg_right hm (show 0 ≤ 3*(n:ℝ)^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hh (show 0 ≤ 3*(n:ℝ)^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hr (sq_nonneg (n:ℝ))
  have h₆ := mul_le_mul_of_nonneg_left h.dim' (sq_nonneg (n:ℝ))
  unfold encoding;dsimp only
  field_simp at h₃ h₄ hw ⊢
  nlinarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg e),mul_le_mul_of_nonneg_right h₂ (sq_nonneg e),
    mul_le_mul_of_nonneg_right h₅ (sq_nonneg e),mul_le_mul_of_nonneg_right h₆ (sq_nonneg e),
    show 0 ≤ (n:ℝ)^2*X by positivity]

theorem additive_runtime (h : SizedWork L e (Sections.mass η n) n) (hd : 1/2 ≤ d)
    (hη : 0 < η) (hη' : η ≤ 1) :
    encoding n (Test.capped e n) (copies₁ L e (Sections.mass η n) d n)
      (copies₂ e (Sections.mass η n) n) L e (η/8) ≤ 16000*(n:ℝ)^2*Sections.mass η n/e^2 := by
  have he := h.pos
  have hl : 0 < Real.log (last n) := by linarith [h.large]
  have hx : 0 < Sections.mass η n := by linarith [h.dim,h.growth]
  exact runtime h (by positivity) (by linarith) (by rw [show 8*(η/8)=η by ring])
    (additive_copies h hd) (late_copies h (Nat.ceil_lt_add_one (by positivity)).le)

theorem exact_runtime (h : SizedWork L e (zeroMass L n) n)
    (hd : 0 < δ) (hu : δ ≤ 1/8) (hx : Sections.mass (8*δ) n ≤ zeroMass L n) :
    encoding n (Test.exactCap e n) (exact₁ L e n)
      (exact₂ L e n) L e δ ≤ 16000*L*(n:ℝ)^5/e^2 := by
  have he := h.pos
  have hl : 0 < Real.log (last n) := by linarith [h.large]
  have hL := h.Lpos
  refine (runtime h hd hu hx (exact_copies h) (late_copies h ?_)).trans_eq ?_
  · unfold exact₂ zeroMass
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_left
      (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    nlinarith [show 0 ≤ L*(n:ℝ)^3 by positivity]
  unfold zeroMass;ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Iterations -/

open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Schedule Sections Stage.Pivot
variable {n : ℕ} {L e V X δ : ℝ}

theorem iterations (h : Schedule.Large L e X n) (hr : Room L e V δ n) (hu : δ ≤ 1/8)
    {s d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ Schedule.high L δ) (hd : 1/(64*(n:ℝ)^3) ≤ d) :
    Stage.Pivot.width (s/d) ≤ n^2 := by
  have hn := hr.dim
  have hp : 0 < (n:ℝ) := by linarith
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hd' := (show 0 < 1/(64*(n:ℝ)^3) by positivity).trans_le hd
  have ht := (Real.exp_pos _).trans_le hr.eig
  have hδ : 0 < δ := by linarith
  have hw : 1 ≤ Schedule.high L δ := by unfold Schedule.high;rw [le_div_iff₀ hδ];linarith [Real.add_one_le_exp L,h.Lpos]
  have hh : s/d+1 ≤ Schedule.high L δ*128*(n:ℝ)^3 := by
    have hv := div_le_div₀ (by linarith : 0 ≤ Schedule.high L δ) hs' (by positivity) hd
    rw [one_div, div_inv_eq_mul] at hv
    nlinarith [mul_le_mul hw (one_le_pow₀ hn' (n:=3)) (by norm_num) (by linarith)]
  have hl := Real.log_le_log (show 0 < s/d+1 by positivity) hh
  rw [show Schedule.high L δ = Real.exp L / (δ/2) by unfold Schedule.high;ring,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) ht.ne',Real.log_exp,Real.log_pow] at hl
  have hb := (abs_le.mp (hr.logs (δ/2) hr.eig (by linarith))).1
  have hg : Real.log (s/d+1) ≤ (n:ℝ)^2/2 := by
    push_cast at hl
    nlinarith [Real.log_le_sub_one_of_pos hp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128),h.big]
  unfold Stage.Pivot.width
  rw [Nat.ceil_le,div_le_iff₀ (by linarith [logtwo]),Nat.cast_pow]
  nlinarith [mul_le_mul_of_nonneg_left logtwo (sq_nonneg (n:ℝ))]

theorem resolution (h : Schedule.Large L e X n) (hr : Room L e V δ n) :
    1/(64*(n:ℝ)^3) ≤ tol e n/2 ∧ 1/(64*(n:ℝ)^3) ≤ 1/(2*(n:ℝ)^2) ∧
      1/(64*(n:ℝ)^3) ≤ Sections.step e n/(2*n) := by
  have hn := hr.dim
  have hp : 0 < (n:ℝ) := by linarith
  have he := hr.eps
  rw [div_le_iff₀ hp] at he
  have hb : 1 ≤ (1-8*e)*Real.log (Sections.first n) := by nlinarith [h.first,h.small,h.Lpos]
  refine ⟨?_,?_,?_⟩
  · unfold tol;field_simp;linarith
  · field_simp;linarith
  unfold Sections.step;field_simp
  nlinarith [mul_le_mul_of_nonneg_left hb hp.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
