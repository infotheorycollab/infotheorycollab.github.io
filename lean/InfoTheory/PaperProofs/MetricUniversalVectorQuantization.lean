import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.RootBound
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Optimum
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Trajectory
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Dictionary
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Endpoint
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Tails
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Star
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Pivot
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Spiked
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Sections
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Direct
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Pointwise
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Probe
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Bisection
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.LastPacket
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Plane
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Transport
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Reserve
import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Blocks
import Lean

/-! Variational optimum, its analytic derivatives and ceiling, and the continuous control problem. Includes Gaussian operational equality, random coding and finite algorithms, the isotropic minimax result and the spherical and iid benchmarks. -/
noncomputable section
/-! ## Rounded exact-slack extension for Theorem 7 -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot Encode Sections Schedule Jacobi
variable {L e T R d : ℝ}

theorem amplified_mesh (hL : 0 < L) (he : 0 < e) (hu : e ≤ 1/20) :
    ∀ᶠ n : ℕ in atTop,
      Amplifies L e (zeroMass L n) (zeroMass L n) (9*Real.log n)
        (8*Real.log n) (20*n*L) n (copies₁ L e (zeroMass L n) (1/2) n) := by
  filter_upwards [eventually_sized hL he hu zero_lt_one le_rfl,
    amplification hL he hu zero_lt_one le_rfl,
    root_limit.eventually (eventually_ge_atTop (80/e))] with n hs ha ht
  have h := hs.2
  have hn : 1 ≤ (n:ℝ) := by linarith [h.dim]
  have hl := Real.log_pos (by linarith [h.dim] : 1 < (n:ℝ))
  have hp := h.limits.1
  have hi := ha.1 1 zero_lt_one (by norm_num)
  refine ⟨he,hi.nonneg,hp,hi.poolsize,hi.margin,?_⟩
  have hr := h.t
  have hb := (scales hn hr).1.2
  rw [div_le_iff₀ he] at ht
  have hw : 80 ≤ e*root n^2 := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show root n ≤ root n^2 by nlinarith) he.le]
  have ht' : 20*n*L ≤ pad L e n*Real.log n := by
    rw [←(Sections.identities hn).2.2]
    have hp' : e*L*n ≤ 4*pad L e n*root n^2 := by
      linarith [h.padding,mul_le_mul_of_nonneg_left hb hp.le]
    linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ L*n by positivity),
      mul_le_mul_of_nonneg_right hp' (sq_nonneg (root n))]
  have h' := (div_le_iff₀ (by positivity : 0 < (1/2:ℝ)*pad L e n*Real.log n)).mp
    (Nat.le_ceil (zeroMass L n/((1/2)*pad L e n*Real.log n)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 2*(1/2*pad L e n*Real.log n) ≤ pad L e n*(8*Real.log n)-20*n*L by
      linarith [mul_pos hp hl]) (Nat.cast_nonneg (copies₁ L e (zeroMass L n) (1/2) n)))
  unfold copies₁;linarith

theorem rounded_scheme (hT : 0 < T) (hL : T < L) (he : 0 < e) (hu : e ≤ 1/20)
    (hd : 0 < d) (he' : 1+24*e ≤ Real.exp d)
    (ha : (T+d)+optimum (T+d) ≤ L) (hR : 0 < R) (hb : L/(2*(1-8*e)*Real.log 2)+e ≤ R) :
    ∀ᶠ n : ℕ in atTop,
      ∃ S : Scheme n (Test.capped e n) (copies₁ L e (zeroMass L n) (1/2) n) (copies₂ e (zeroMass L n) n)
        L e (minRegular T e n) (zeroMass L n) true,
        (Schedule.draws (copies₁ L e (zeroMass L n) (1/2) n) (copies₂ e (zeroMass L n) n) n L e).real
          {z | ¬S.Works (fun _ : Unit => law n) T R 0 z} ≤ 2*Real.exp (-(zeroMass L n)) := by
  have hl := hT.trans hL
  filter_upwards [sufficient hl he hu zero_lt_one le_rfl,amplified_mesh hl he hu,
    criterion he hu,Encode.reliable he hu,room hl he (by linarith : 1 ≤ 1+100*L),
    permissions hl he hu (1000*L^2) (by positivity),
    description hl he hu zero_lt_one le_rfl zero_lt_one,large (1/R),exact_entropy hL he,
    exact_fallback he hl hL.le]
    with n hn hg hh hr hV hp hw ht hx hf
  have h := hn.2
  have hpos : 0 < (n:ℝ) := by linarith [h.dim]
  let : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast hpos)⟩
  have hpad := h.toSized.limits.1
  have hX : 0 < zeroMass L n := by unfold zeroMass;positivity
  have hlast : 0 < Real.log (last n) := by linarith [h.large]
  have hlog := Real.log_pos (by linarith [h.dim] : 1 < (n:ℝ))
  let : NeZero (copies₁ L e (zeroMass L n) (1/2) n) := ⟨Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity))⟩
  let : NeZero (copies₂ e (zeroMass L n) n) := ⟨Nat.ne_of_gt (Nat.ceil_pos.mpr (by positivity))⟩
  let δ := minRegular T e n
  have hδ : 0 < δ := by unfold δ minRegular;positivity
  have hδ' : δ ≤ 1/8 := by
    have hx := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ (n:ℝ)*T by positivity))
    unfold δ minRegular;nlinarith
  obtain ⟨P⟩ := design h hδ hδ' hx (Test.capped e n) true
  have hs := hV δ (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hL.le hpos.le))) (by positivity))
  have hh' : 1 ≤ n*R := by rw [div_le_iff₀ hR] at ht;exact ht
  have hq : 800*zeroMass L n ≤ copies₂ e (zeroMass L n) n*e^3*Real.log (last n) := by
    have hv := (div_le_iff₀ (by positivity : 0 < e^3*Real.log (last n))).mp
      (Nat.le_ceil (5000*zeroMass L n/(e^3*Real.log (last n))))
    unfold copies₂;linarith [show 0 < zeroMass L n by unfold zeroMass;positivity]
  have ht' := hw.2.1
  rw [show (4:ℝ)+1=↑(5:ℕ) by norm_num,Real.rpow_natCast] at ht'
  have hc := hp h ht'
  rw [show 1000*L^2*(n:ℝ)^4 = 1000*(n:ℝ)^4*L^2 by ring] at hc
  refine ⟨⟨inferInstance,inferInstance,inferInstance,P,P.exactF,Or.inr rfl⟩,?_⟩
  have hi : (Fintype.card Unit:ℝ) ≤ Real.exp (zeroMass L n-zeroMass L n) := by simp
  refine le_trans (measureReal_mono ?_) (hh P P.exactF (fun _ : Unit => law n) hi h hh' hb
    (fun i => (P.Q i).runs.safe_zero h hs) hc hg hq (hr.1 true))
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

theorem printed_rounded (hr : 0 < r) (hη : 0 < η) (hd : 0 < Δ)
    (hq : r+Δ+price (r+Δ) ≤ r+price r+η/4)
    (ha : 0 < η') (hb : η' ≤ (2:ℝ)^(2*Δ)-1)
    (he : 0 < e) (hu : e ≤ 1/20) (he' : e ≤ η'/24)
    (hs : gross (r+Δ) η'/(1-8*e)+e ≤ r+Δ+price (r+Δ)+η/3) :
    let L := clockRate (r+Δ) η'
    ∀ᶠ n : ℕ in atTop,
      ∃ S : Scheme n (Test.capped e n) (copies₁ L e (zeroMass L n) (1/2) n) (copies₂ e (zeroMass L n) n)
        L e (minRegular (scale*r) e n) (zeroMass L n) true,
        (Schedule.draws (copies₁ L e (zeroMass L n) (1/2) n) (copies₂ e (zeroMass L n) n) n L e).real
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
  refine rounded_scheme ht hl he hu hd' hw ?_ (by positivity : 0 < r+price r+η) ?_
  · rw [←mul_add,clock];linarith
  rw [gross_fit _ _ hu];linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian


open Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Sections
variable {n : ℕ} {e L δ : ℝ}

theorem rounded_runtime (h : SizedWork L e (zeroMass L n) n)
    (hd : 0 < δ) (hu : δ ≤ 1/8) (hx : Sections.mass (8*δ) n ≤ zeroMass L n) :
    encoding n (Test.capped e n) (copies₁ L e (zeroMass L n) (1/2) n)
      (copies₂ e (zeroMass L n) n) L e δ ≤ 16000*L*(n:ℝ)^5/e^2 := by
  have he := h.pos
  have hl : 0 < Real.log (last n) := by linarith [h.large]
  have hL := h.Lpos
  refine (runtime h hd hu hx (additive_copies h le_rfl) (late_copies h ?_)).trans_eq ?_
  · unfold copies₂ zeroMass
    exact (Nat.ceil_lt_add_one (by positivity)).le
  unfold zeroMass;ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Obstruction -/

open MeasureTheory Real WithLp
open scoped RealInnerProductSpace Classical
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n M m b B : ℕ} {e c : ℝ}
theorem directional_inradius {Z : Fin B → Vec n} (hz : short Z)
    (he : 0 < e) (hu : e ≤ 1/20) (hc : 0 < c)
    (hn : 0 < (n:ℝ))
    {u : Vec n} (hx : radiusSq u = 1)
    (h : ∃ j, 1+3*e ≤ lin u (Z j)/Real.sqrt (2*(1-8*e)*c)) :
    ∃ j, 0 < radiusSq (Z j) ∧ radiusSq (standardize (Z j)) = 1 ∧
      1/2*Real.sqrt (2*(1-8*e)*c/n) ≤ lin u (standardize (Z j)) := by
  obtain ⟨j,hh⟩ := h
  have hr : 0 < 1-8*e := by linarith
  have hv : 0 < Real.sqrt (2*(1-8*e)*c) := by positivity
  have hi := (le_div_iff₀ hv).mp hh
  have hl : Real.sqrt (2*(1-8*e)*c) ≤ lin u (Z j) := by nlinarith
  have hj : 0 < radiusSq (Z j) := by
    have h₁ : |lin u (Z j)| ≤ len u*len (Z j) := cauchy _ _
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs,mul_pow,len_sq,len_sq] at h₂
    change _ ≤ radiusSq u * radiusSq (Z j) at h₂
    rw [hx,one_mul] at h₂
    exact (sq_pos_of_pos (hv.trans_le hl)).trans_le h₂
  refine ⟨j,hj,?_,?_⟩
  · rw [standardize,scale_norm,inv_pow,Real.sq_sqrt hj.le,inv_mul_cancel₀ hj.ne']
  have ht'' : Real.sqrt (radiusSq (Z j)) ≤ 2*Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hj.le]
    linarith [hz j]
  rw [standardize,scale_lin,← div_eq_inv_mul,Real.sqrt_div (by positivity)]
  rw [show 1/2*(Real.sqrt (2*(1-8*e)*c)/Real.sqrt n) = Real.sqrt (2*(1-8*e)*c)/(2*Real.sqrt n)
      by field_simp]
  exact div_le_div₀ (hv.trans_le hl).le hl (by positivity) ht''

/-- Trace-one tests with an operator bound, as in the printed star condition. -/
def UniformStar (Z : Fin B → Vec n) (e c : ℝ) :=
  ∀ u P, radiusSq (n:=n) u = 1 → totalSq P = 1 →
    (∀ v, radiusSq (n:=n) v = 1 → score P v ≤ e/(4*c)) →
    ∃ j, lin u (Z j)/Real.sqrt (2*(1-8*e)*c) ∈ Set.Icc (1+3*e) 2 ∧
      score P (Z j) ≤ 1+2*e

theorem operator_test {S : Finset (Fin n)} (hs : 0 < (S.card:ℝ)) (x : Vec n) :
    score (traceOne S) x ≤ radiusSq x / S.card := by
  unfold score radiusSq
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · rw [traceOne,ite_eq_left hi,show lin ((Real.sqrt S.card)⁻¹ • axis i) x =
      (Real.sqrt S.card)⁻¹*lin (axis i) x by simp [lin,Finset.mul_sum,mul_assoc],
      axis_lin,mul_pow,inv_pow,Real.sq_sqrt hs.le,div_eq_inv_mul]
  simp [traceOne,hi,lin]; positivity

theorem obstruction_operator (hb : 1 ≤ (b:ℝ)) (hm : 0 < (M:ℝ)) (hpart : n ≤ M*b)
    (hm' : b ≤ m) (hm'' : m ≤ n) (he : 0 < e) (hu : e ≤ 1/20) (hc : 0 < c)
    (ht : 4*c ≤ e*m) (hn : 1+2*e < (n:ℝ)/m)
    (i : Fin n) (hB : M*2^(18*b) ≤ B) :
    ∃ A : Fin B → Vec n, (∀ j, radiusSq (A j) = 1) ∧
      (∀ u, radiusSq u = 1 → ∃ j, 1/(3*Real.sqrt M) ≤ lin u (A j)) ∧
      ¬UniformStar (fun j => Real.sqrt n • A j) e c := by
  have hb' : 0 < b := by exact_mod_cast (by linarith : 0 < (b:ℝ))
  obtain ⟨p,hp⟩ := divide hb' hpart
  obtain ⟨A,ha,hh,hx⟩ := block_family hp hm hb i hB
  let F : Fin B → Vec n := fun j l => A j l
  have hf (j : Fin B) : radiusSq (F j) = 1 := (norm_sq _).trans (by rw [ha,one_pow])
  refine ⟨F,hf,?_,?_⟩
  · intro u hu
    have hz : ‖toLp 2 u‖ = 1 := by
      have h := norm_sq (toLp 2 u)
      change radiusSq u = _ at h
      nlinarith [norm_nonneg (toLp 2 u)]
    obtain ⟨j,hj⟩ := hx _ hz
    refine ⟨j,?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hj
    simpa [F,lin,dotProduct] using hj
  obtain ⟨S,hS,_,hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (fibre p (p i))) ((hp _).trans hm') (by simpa using hm'')
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast (hb'.trans_le hm')
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast ((hb'.trans_le hm').trans_le hm'')
  have hs : 0 < (S.card:ℝ) := by rwa [hcard]
  have hax (v : Vec n) (hv : radiusSq v = 1) : score (traceOne S) v ≤ e/(4*c) := by
    refine (operator_test hs v).trans ?_
    rw [hv,hcard,div_le_div_iff₀ hm₀ (by positivity)]
    linarith
  intro h
  obtain ⟨j,hj,hv⟩ := h _ _ (axis_unit i) (trace_one hs) hax
  have hd : 0 < 1-8*e := by linarith
  have hr : 0 < Real.sqrt (2*(1-8*e)*c) := by positivity
  have hi := (le_div_iff₀ hr).mp hj.1
  have hj' : A j i ≠ 0 := by
    intro hz
    rw [scale_lin,axis_lin,show F j i = 0 from hz,mul_zero] at hi
    exact (by positivity : 0 < (1+3*e)*Real.sqrt (2*(1-8*e)*c)).not_ge hi
  have ho (l : Fin n) (hl : l ∉ S) : (Real.sqrt n • F j) l = 0 := by
    have hl' := hh j hj' l (fun h => hl (hS h))
    simp [F,hl']
  rw [test_score hs _ ho,scale_norm,hf,mul_one,Real.sq_sqrt hn₀.le,hcard] at hv
  exact hn.not_ge hv

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

/-! ## AsymptoticBlock -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike
open Stage.Pivot
variable {n b M : ℕ} {e α : ℝ}
theorem obstruction_operator_eventually (he : 0 < e) (hu : e ≤ 1/20) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let B := polynomial (degree₁ e R) n
      ∃ A : Fin B → Vec n, (∀ j, radiusSq (A j) = 1) ∧
        (∀ u, radiusSq u = 1 → ∃ j, Real.sqrt (Real.log n/n)/6 ≤ lin u (A j)) ∧
        ¬UniformStar (fun j => Real.sqrt n • A j) e (Real.log B) := by
  let α := degree₁ e R
  have ha : 120 ≤ α := (le_div_iff₀ he).mpr (by linarith : 120*e ≤ 6) |>.trans
    (degree_bounds he hu R).1
  have hp : 0 < α := by linarith
  filter_upwards [large 1,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1),log_margin (e/(32*(α+1))) (by positivity)] with n hn hl ht
  change 1 ≤ Real.log n at hl
  have hn' : 0 < (n:ℝ) := by linarith
  have hn₀ : 0 < n := by exact_mod_cast hn'
  have hl' : 0 < Real.log n := by linarith
  let B := polynomial α n
  let c := Real.log B
  let b := ⌈Real.log n⌉₊
  let m := ⌈4*c/e⌉₊
  let M := ⌈(n:ℝ)/b⌉₊
  have hc : α*Real.log n ≤ c := poly_log _ _
  have hc' : c ≤ α*Real.log n+1 := poly_upper hp hn
  have hc₀ : 0 < c := (mul_pos hp hl').trans_le hc
  have hb : Real.log n ≤ b := Nat.le_ceil _
  have hb' : (b:ℝ) ≤ Real.log n+1 := (Nat.ceil_lt_add_one hl'.le).le
  have hb₀ : 1 ≤ (b:ℝ) := hl.trans hb
  have hb₁ : 0 < (b:ℝ) := hl'.trans_le hb
  have hm : 4*c/e ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) ≤ 4*c/e+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*c/e)).le
  have hm₀ : 0 < (m:ℝ) := (by positivity : 0 < 4*c/e).trans_le hm
  have hbm : b ≤ m := Nat.ceil_mono ((le_div_iff₀ he).mpr (by
    linarith [mul_le_mul_of_nonneg_right ha hl'.le,mul_le_mul_of_nonneg_right hu hl'.le]))
  have hmn : 2*(m:ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ he
    rw [div_mul_eq_mul_div] at ht
    have h := (le_div_iff₀ (by positivity : 0 < 32*(α+1))).mp ht
    have h' := mul_le_mul_of_nonneg_right hm' he.le
    rw [add_mul,div_mul_cancel₀ _ he.ne'] at h'
    linarith [mul_pos hp hl']
  have hmn' : m ≤ n := by exact_mod_cast (by linarith : (m:ℝ) ≤ n)
  have hb₂ : (b:ℝ) ≤ n := by exact_mod_cast hbm.trans hmn'
  have hM : (n:ℝ)/b ≤ M := Nat.le_ceil _
  have hM' : 0 < (M:ℝ) := (by positivity : 0 < (n:ℝ)/b).trans_le hM
  have hM₀ : M ≤ n := Nat.ceil_le.mpr (div_le_self hn'.le hb₀)
  have hpart : n ≤ M*b := by exact_mod_cast (div_le_iff₀ hb₁).mp hM
  have hx : 1+2*e < (n:ℝ)/m := by rw [lt_div_iff₀ hm₀];nlinarith
  obtain ⟨A,ha₁,ha₂,ha₃⟩ := obstruction_operator hb₀ hM' hpart hbm hmn' he hu hc₀
    (by linarith [(div_le_iff₀ he).mp hm]) hx ⟨0,hn₀⟩ (fitting hn hl ha hb' hM₀)
  refine ⟨A,ha₁,fun u hu => ?_,ha₃⟩
  obtain ⟨j,hj⟩ := ha₂ u hu
  refine ⟨j,le_trans ?_ hj⟩
  have h₁ : (M:ℝ) ≤ n/(b:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/b)).le
  have h₂ : (M:ℝ)*b ≤ n+b := by
    have hh := mul_le_mul_of_nonneg_right h₁ hb₁.le
    rwa [add_mul,div_mul_cancel₀ _ hb₁.ne',one_mul] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,div_pow,mul_pow,one_pow,Real.sq_sqrt hM'.le,Real.sq_sqrt (by positivity),
    show Real.log n/n/6^2 = Real.log n/(n*6^2) by field_simp,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hb hM'.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Spike

end

open Lean in
run_cmd do
  let ns := `InfoTheory.PaperProofs.MetricUniversalVectorQuantization
  let env ← getEnv
  for decl in [`all_rates, `price_odd, `price_prime, `price_second, `price_cap,
      `pair_canonical, `pair_unique, `price_root_bound, `boundary_behavior,
      `Control.continuous_control, `Control.exists_start, `Control.schedule_exists,
      `matching_spectra, `Limit.diagonal, `Stage.Step.tracking, `Stage.Step.active,
      `Gaussian.Haar.converse, `Gaussian.additive_converse, `Gaussian.achieves_iff,
      `Gaussian.zero_slack_net, `Gaussian.water_level, `Gaussian.operational,
      `two_atom, `g₁_second, `dual_second, `lagrangian_second, `optimizer_analytic,
      `ceiling_formula, `Origin.expansion, `Tail.expansion,
      `Gaussian.hw, `Stage.relative_grid, `Stage.grid, `Gaussian.truncated, `Gaussian.crossing,
      `Gaussian.argmax, `Gaussian.quadratic_displacement,
      `Gaussian.uniform_tail, `Gaussian.simultaneous, `Gaussian.star_eventually,
      `Stage.Pivot.factor, `Stage.Pivot.back_substitution, `Stage.Pivot.covariance,
      `Stage.Pivot.bit_cost, `Stage.Pivot.magnitude, `Stage.Pivot.range_sq,
      `Gaussian.Block.projected_tail, `Gaussian.Spike.fixed_optimum, `Gaussian.Spike.root_gap,
      `Gaussian.Spike.necessary, `Gaussian.Spike.oracle_spike,
      `Gaussian.Spike.adaptive_counterexample, `Gaussian.Spike.geometric_upper,
      `Gaussian.Spike.basis, `Gaussian.Spike.flat, `Gaussian.Spike.span_axis,
      `Gaussian.Spike.required, `Gaussian.Spike.directional_inradius, `Gaussian.Spike.obstruction_operator_eventually, `Gaussian.Spike.obstruction_eventually,
      `Gaussian.Sections.margin, `Gaussian.Sections.Margin.op,
      `Gaussian.Sections.Margin.rounding, `Gaussian.Sections.Margin.lu,
      `Gaussian.Sections.description, `Gaussian.conditional_hw, `Gaussian.Test.stage_one,
      `Stage.Step.encoded, `Stage.Step.shortcut, `Gaussian.Pool.pooled,
      `Stage.Pivot.op_test, `Stage.Pivot.cubic, `Stage.Pivot.packet, `Stage.Pivot.eventual_headers,
      `Gaussian.Finish.distortion, `Gaussian.Block.stage_two,
      `Gaussian.Encode.Plan.completed, `Gaussian.Encode.Plan.replay, `Gaussian.root_transfer, `Gaussian.Sections.amplification,
      `Gaussian.Schedule.Partition.assemble, `Gaussian.Schedule.Modes.finish, `Stage.Pivot.Solver.size,
      `Gaussian.Encode.Plan.across, `Gaussian.gaussian_iso, `Gaussian.additive_expected, `Gaussian.exact_expected,
      `Gaussian.Encode.Chain.effective, `Gaussian.Encode.Chain.legal,
      `Gaussian.Encode.Stream.bit_budget, `Gaussian.Encode.Stream.codebook,
      `Gaussian.Schedule.construct, `Gaussian.Schedule.Runs.safe_add, `Gaussian.Schedule.Runs.safe_zero, `Gaussian.Schedule.simultaneous_books,
      `Gaussian.Jacobi.approximation, `Gaussian.Jacobi.cover, `Gaussian.Jacobi.transfer, `Gaussian.Jacobi.lower,
      `Gaussian.printed_additive, `Gaussian.printed_rounded, `Gaussian.Machine.rounded_runtime, `Gaussian.printed_exact,
      `Gaussian.Machine.charge, `Gaussian.Machine.lazy_scan, `Gaussian.Machine.SizedWork.estimates, `Gaussian.Machine.additive_runtime, `Gaussian.Machine.exact_runtime, `Gaussian.Machine.iterations,
      `Gaussian.Reserve.stream, `Gaussian.Reserve.double, `Gaussian.Reserve.walk, `Gaussian.Reserve.cardinal,
      `Gaussian.Intrinsic.uniform, `Gaussian.Intrinsic.dual, `Gaussian.Intrinsic.exact_lower,
      `Gaussian.Sphere.isotropic, `Gaussian.Sphere.average, `Gaussian.Sphere.transfer, `Gaussian.Intrinsic.uniform_sphere, `Gaussian.Sphere.equivalence,
      `Gaussian.Blocks.limit, `Gaussian.Blocks.random,
      `Gaussian.Blocks.iid_lower, `Gaussian.Blocks.achievability,
      `Gaussian.Blocks.Coin.root, `Gaussian.Blocks.Coin.better,
      `Gaussian.Blocks.Coin.rademacher, `Gaussian.Blocks.Coin.all_metrics, `Gaussian.Blocks.Coin.half,
      `Gaussian.Blocks.Box.shannon, `Gaussian.Blocks.Box.shaping,
      `Gaussian.Blocks.Box.scalar, `Gaussian.Blocks.Slab.isotropic, `Gaussian.Blocks.Slab.coin, `Gaussian.Blocks.Slab.box,
      `Gaussian.Machine.trace_ok, `Gaussian.Machine.schedule_tail, `Gaussian.Machine.rejected, `Gaussian.Machine.recovered, `Gaussian.Machine.execution, `Gaussian.Machine.ReserveCost.process_ok, `Gaussian.Machine.ReserveCost.time] do
    unless env.contains (ns ++ decl) do
      throwError "missing theorem {decl}"
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
