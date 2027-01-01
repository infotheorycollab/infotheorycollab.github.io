import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.LinearizationAlg
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.HockeyPlugin

/-! The common-frame stage of the two-stage estimator. To avoid a separate
formalization of the Bures metric, request a constant-factor improvement
in coarse tomography. Then the ordinary Hilbert–Schmidt triangle inequality
suffices. The proof of existence of the projection uses classical choice.
An efficient SDP implementation is a separate question. -/
noncomputable section
open Matrix Finset Real InfoTheory
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.LinearizationAlg
open Recovery (Op Hist power)
open Product RareBlock

variable {r : ℕ} {η κ ε : ℝ}

def dist (a b : DensityMatrix r) := frob (CFC.sqrt a.mat - CFC.sqrt b.mat)

lemma dist_triangle (a b c : DensityMatrix r) : dist a c ≤ dist a b + dist b c :=
  frob_triangle _ _ _

lemma dist_bounds (a b : DensityMatrix r) :
    2*(1-rootFidelity a b) ≤ dist a b ^ 2 ∧ dist a b ^ 2 ≤ 4*(1-rootFidelity a b) := by
  have he : dist a b ^ 2 = 2-2*(CFC.sqrt a.mat*CFC.sqrt b.mat).trace.re := by
    rw [dist,frob_sq,hs_sub_left,hs_sub,hs_sub,hs_comm (CFC.sqrt b.mat) (CFC.sqrt a.mat),
      sqrt_hs a.posSemidef,sqrt_hs b.posSemidef,a.trace_one,b.trace_one,Complex.one_re,
      hs,(sqrt_psd a.mat).isHermitian.eq]
    ring
  have hl : (CFC.sqrt a.mat*CFC.sqrt b.mat).trace.re ≤ rootFidelity a b :=
    (Complex.re_le_norm _).trans (abs_trace_le_traceNorm _)
  rw [he]
  constructor
  · linarith
  · nlinarith only [fidelity_sq_le_affinity a b, sq_nonneg (1-rootFidelity a b)]

lemma smooth_dist (hr : 0 < r) (a : DensityMatrix r) (h : 0 ≤ η) (h' : η ≤ 1) :
    dist (smooth hr a h h') a ≤ 2*√η := by
  let w := ((1-η:ℝ):ℂ) • a.mat
  have hw : w.PosSemidef := a.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr h'))
  have ht : w.trace.re = 1-η := by simp [w,trace_smul,a.trace_one]
  have ha : w ≤ a.mat := by
    rw [Matrix.le_iff,show a.mat-w = (η:ℂ) • a.mat by unfold w; push_cast; module]
    exact a.posSemidef.smul (Complex.zero_le_real.mpr h)
  have hb : w ≤ (smooth hr a h h').mat := by
    apply le_add_of_nonneg_right
    exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr
      (div_nonneg h (Nat.cast_nonneg r)))).nonneg
  have ha' : a.mat.trace.re - w.trace.re ≤ η := by rw [a.trace_one,Complex.one_re,ht]; linarith
  have hb' : (smooth hr a h h').mat.trace.re - w.trace.re ≤ η := by
    rw [DensityMatrix.trace_one,Complex.one_re,ht]; linarith
  rw [two_mul]
  exact (frob_triangle _ (CFC.sqrt w) _).trans
    (add_le_add (sqrt_shift hw hb hb').2 (sqrt_shift hw ha ha').1)

def Near (η : ℝ) (x y : DensityMatrix r) := 1-rootFidelity x y ≤ η/64

lemma coarse (hr : 0 < r) (h : 0 < η) (h' : η ≤ 1)
    {x a : DensityMatrix r} (hx : Near η x a) :
    dist (smooth hr x (show 0 ≤ η/4 by positivity) (by linarith)) a ≤ (5/4)*√η := by
  have ht : dist x a ≤ √η/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold Near at hx
    nlinarith only [(dist_bounds x a).2, hx,sq_sqrt h.le]
  apply (dist_triangle _ x _).trans
  apply (add_le_add (smooth_dist _ _ _ _) ht).trans
  rw [sqrt_div h.le,show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]]
  linarith

/-- An admissible solver is allowed additive η/4 loss on the
max-min fidelity objective. All its inputs precede the true pair. -/
def Admissible (κ η : ℝ) (x y u v : DensityMatrix r) :=
  u.mat ≤ (κ:ℂ) • v.mat ∧
  ((∃ a b : DensityMatrix r, a.mat ≤ (κ:ℂ) • b.mat ∧
      1-rootFidelity a x ≤ η ∧ 1-rootFidelity b y ≤ η) →
    1-rootFidelity u x ≤ 5*η/4 ∧ 1-rootFidelity v y ≤ 5*η/4)

theorem exists_admissible (hκ : 1 ≤ κ) (h : 0 < η) (x y : DensityMatrix r) :
    ∃ u v, Admissible κ η x y u v := by
  by_cases hc : ∃ a b : DensityMatrix r, a.mat ≤ (κ:ℂ) • b.mat ∧
      1-rootFidelity a x ≤ η ∧ 1-rootFidelity b y ≤ η
  · obtain ⟨u,v,hd,ha,hb⟩ := hc
    exact ⟨u,v,hd,fun _ => ⟨by linarith,by linarith⟩⟩
  refine ⟨x,x,?_,fun H => (hc H).elim⟩
  rw [Matrix.le_iff,show (κ:ℂ) • x.mat - x.mat = ((κ-1:ℝ):ℂ) • x.mat by push_cast; module]
  exact x.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hκ))

lemma after_projection (hr : 0 < r) (h : 0 < η) (h' : η ≤ 1) {a u x : DensityMatrix r}
    (hx : dist x a ≤ (5/4)*√η) (hu : 1-rootFidelity u x ≤ 5*η/4) :
    1-rootFidelity (smooth hr u h.le h') a ≤ 17*η := by
  have hux : dist u x ≤ (9/4)*√η := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [(dist_bounds u x).2,hu,sq_sqrt h.le,h]
  have ht := (dist_triangle (smooth hr u h.le h') u a).trans
    (add_le_add (smooth_dist hr u h.le h') ((dist_triangle u x a).trans (add_le_add hux hx)))
  have hs := pow_le_pow_left₀ (show 0 ≤ dist (smooth hr u h.le h') a from frob_nn _) ht 2
  nlinarith only [(dist_bounds (smooth hr u h.le h') a).1,hs,sq_sqrt h.le,h]

/-- One fixed second-stage experiment for each pair of classical
estimates. The same experiment must work for all compatible inputs. -/
theorem stage1_ready (hr : 0 < r) (hk : 1 ≤ κ) (h : 0 < η) (h' : η ≤ 1) (he : 0 < ε)
    (hbud : 340*κ*η*log (exp 2*r/η) ≤ ε/3)
    (hsmall : 68*κ*η ≤ 1) {S : ℕ} (hs : 0 < S)
    (hcost : 144*(2*(4/exp 1^2+log (exp 1+κ)^2)+68*η*log (r/η)^2+3*κ)/ε^2 ≤ S)
    (x y : DensityMatrix r) :
    ∃ (N : ((Fin S → Fin r) × (Fin S → Fin r)) → Op (Hist S (Fin r × Fin r)))
      (out : ((Fin S → Fin r) × (Fin S → Fin r)) → ℝ),
      (∀ p, (N p).PosSemidef) ∧ ∑ p, N p = 1 ∧
      ∀ ρ σ : DensityMatrix r, ρ.mat ≤ (κ:ℂ) • σ.mat → Near η x ρ → Near η y σ →
        (∑ p, if ε < |out p - entropyD ρ σ| then
          (N p * power S (ρ.mat ⊗ₖ σ.mat)).trace.re else 0) ≤ 1/6 := by
  let f (t : DensityMatrix r) := smooth hr t (show 0 ≤ η/4 by positivity) (by linarith)
  obtain ⟨u,v,huv,hprox⟩ := exists_admissible hk h (f x) (f y)
  obtain ⟨N,out,hN,hN',hgood⟩ := linearization_stage2 hr (smooth hr u h.le h')
    (smooth hr v h.le h') hk h h' he (smooth_dom hr hk huv h.le h')
    (smooth_lower hr u h.le h') (smooth_lower hr v h.le h') hbud hsmall hs hcost
  refine ⟨N,out,hN,hN',?_⟩
  intro a b hab ha hb
  have hnear (s t : DensityMatrix r) (hst : Near η s t) : 1-rootFidelity t (f s) ≤ η := by
    have hu : dist (f s) t ≤ (5/4)*√η := coarse hr h h' hst
    have hv := pow_le_pow_left₀ (show 0 ≤ dist (f s) t from frob_nn _) hu 2
    rw [rootFidelity_symm]
    nlinarith only [(dist_bounds (f s) t).1,hv,sq_sqrt h.le,h]
  obtain ⟨hux,hvy⟩ := hprox ⟨a,b,hab,hnear x a ha,hnear y b hb⟩
  exact hgood a b hab (after_projection hr h h' (coarse hr h h' ha) hux)
    (after_projection hr h h' (coarse hr h h' hb) hvy)


variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [Fintype Y] {m n : ℕ}

def stages (m n : ℕ) (D : Type) : Hist (m+n) D ≃ Hist m D × Hist n D where
  toFun x := (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    refine funext (Fin.addCases (fun i => ?_) fun j => ?_)
    · simp
    · simp
  right_inv p := by ext i <;> simp

def combine (M : X → Op (Hist m D)) (N : X → Y → Op (Hist n D)) (p : X × Y) :=
  (M p.1 ⊗ₖ N p.1 p.2).submatrix (stages m n D) (stages m n D)

lemma combine_complete (M : X → Op (Hist m D)) (N : X → Y → Op (Hist n D))
    (hm : ∑ i, M i = 1) (hn : ∀ i, ∑ j, N i j = 1) :
    ∑ p, combine M N p = 1 := by
  have hs : ∑ p : X × Y, (M p.1 ⊗ₖ N p.1 p.2) = (1 : Op (Hist m D × Hist n D)) := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i, ∑ j, (M i ⊗ₖ N i j) = M i ⊗ₖ ∑ j, N i j := by
      intro i; ext u v; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
    simp_rw [h1, hn]
    have h2 : ∑ i, (M i ⊗ₖ (1 : Op (Hist n D))) = (∑ i, M i) ⊗ₖ 1 := by
      ext u v; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h2, hm, Matrix.one_kronecker_one]
  have eq : ∑ p, combine M N p =
      (∑ p : X × Y, (M p.1 ⊗ₖ N p.1 p.2)).submatrix (stages m n D) (stages m n D) := by
    ext u v; simp [combine]
  rw [eq,hs]
  ext u v; simp [Matrix.one_apply]

lemma combine_eval (M : X → Op (Hist m D)) (N : X → Y → Op (Hist n D))
    (hm : ∀ i, (M i).PosSemidef) (hn : ∀ i j, (N i j).PosSemidef)
    (T : Op D) (ht : T.PosSemidef) (p : X × Y) :
    (combine M N p * power (m+n) T).trace.re =
      (M p.1 * power m T).trace.re * (N p.1 p.2 * power n T).trace.re := by
  have hp : power (m+n) T =
      (power m T ⊗ₖ power n T).submatrix (stages m n D) (stages m n D) := by
    ext x y
    simp only [power, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
      stages, Equiv.coe_fn_mk]
    exact Fin.prod_univ_add _
  rw [combine,hp,trace_submatrix_mul,← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have h1 := Product.trace_prob (hm p.1) (power_pos ht m)
  have h2 := Product.trace_prob (hn p.1 p.2) (power_pos ht n)
  rw [← h1, ← h2]
  simp [Complex.mul_re]

lemma born_sum (M : X → Op (Hist m D)) (h : ∑ i, M i = 1) (T : Op D) (ht : T.trace = 1) :
    ∑ i, (M i * power m T).trace.re = 1 := by
  simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, h, Matrix.one_mul]
  have htr : (power m T).trace = 1 := by
    change (tensor (H := fun _ : Fin m => D) (fun _ => T)).trace = 1
    rw [tensor_trace]; simp [ht]
  rw [htr, Complex.one_re]

lemma two_stages (M : X → Op (Hist m D)) (N : X → Y → Op (Hist n D))
    (hm : ∀ i, (M i).PosSemidef) (hn : ∀ i j, (N i j).PosSemidef)
    (hm' : ∑ i, M i = 1) (hn' : ∀ i, ∑ j, N i j = 1)
    (T : Op D) (ht : T.PosSemidef) (ht' : T.trace = 1)
    (good : X → Prop) [DecidablePred good] (bad : X × Y → Prop) [DecidablePred bad]
    (hfirst : (∑ i, if good i then 0 else (M i * power m T).trace.re) ≤ 1/12)
    (hsecond : ∀ i, good i →
      (∑ j, if bad (i,j) then (N i j * power n T).trace.re else 0) ≤ 1/6) :
    (∑ p, if bad p then (combine M N p * power (m+n) T).trace.re else 0) ≤ 1/4 := by
  let p (i : X) := (M i * power m T).trace.re
  let q (i : X) (j : Y) := (N i j * power n T).trace.re
  have hp (i : X) : 0 ≤ p i := Observation.expectation_nonneg (hm i).nonneg (power_pos ht m)
  have hq (i : X) (j : Y) : 0 ≤ q i j :=
    Observation.expectation_nonneg (hn i j).nonneg (power_pos ht n)
  simp_rw [combine_eval M N hm hn T ht]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ((if good i then 0 else p i) + p i * (1/6)) := by
      refine sum_le_sum fun i _ => ?_
      change (∑ j, if bad (i,j) then p i*q i j else 0) ≤ _
      simp_rw [← mul_ite_zero]
      rw [← Finset.mul_sum]
      by_cases hi : good i
      · rw [if_pos hi,zero_add]
        exact mul_le_mul_of_nonneg_left (hsecond i hi) (hp i)
      · rw [if_neg hi]
        have hj : (∑ j, if bad (i,j) then q i j else 0) ≤ 1 := by
          apply le_trans _ (born_sum (N i) (hn' i) T ht').le
          exact sum_le_sum fun j _ => by split; exact le_rfl; exact hq i j
        apply (mul_le_mul_of_nonneg_left hj (hp i)).trans
        rw [mul_one]
        exact le_add_of_nonneg_right (mul_nonneg (hp i) (by norm_num))
    _ ≤ 1/4 := by
      rw [sum_add_distrib,← sum_mul,show ∑ i, p i = 1 from born_sum M hm' T ht']
      linarith only [show (∑ i, if good i then 0 else p i) ≤ 1/12 from hfirst]

open scoped Classical in
/-- Input is the two independent coarse tomography experiments on
m copies each, expressed as their joint POVM. Failure 1/24 per
estimate suffices by a union bound. -/
theorem linearization_estimator {d : ℕ} (hr : 0 < r)
    (hk : 1 ≤ κ) (h : 0 < η) (h' : η ≤ 1) (he : 0 < ε)
    (hbud : 340*κ*η*log (exp 2*r/η) ≤ ε/3)
    (hsmall : 68*κ*η ≤ 1) (hs : 0 < n)
    (hcost : 144*(2*(4/exp 1^2+log (exp 1+κ)^2)+68*η*log (r/η)^2+3*κ)/ε^2 ≤ n)
    (hcompress : HockeyPlugin.Compress d r (m+n) κ)
    (M : X → Op (Hist m (Fin r × Fin r))) (x y : X → DensityMatrix r)
    (hm : ∀ i, (M i).PosSemidef) (hm' : ∑ i, M i = 1)
    (htomo : ∀ ρ σ : DensityMatrix r,
      (∑ i, if Near η (x i) ρ ∧ Near η (y i) σ then 0 else
         (M i * power m (ρ.mat ⊗ₖ σ.mat)).trace.re) ≤ 1/12) :
    let Z := X × ((Fin n → Fin r) × (Fin n → Fin r))
    ∃ (N : Z → Op (Hist (m+n) (Fin d × Fin d))) (out : Z → ℝ),
      (∀ p, (N p).PosSemidef) ∧ ∑ p, N p = 1 ∧
      ∀ ρ σ : DensityMatrix d, ρ.mat ≤ (κ:ℂ) • σ.mat → σ.mat.rank ≤ r →
        (∑ p, if ε < |out p - entropyD ρ σ| then
          (N p * power (m+n) (ρ.mat ⊗ₖ σ.mat)).trace.re else 0) ≤ 7/24 := by
  intro Z
  choose N read hN hN' hN'' using fun i =>
    stage1_ready hr hk h h' he hbud hsmall hs hcost (x i) (y i)
  have hc (p : Z) : (combine M N p).PosSemidef :=
    ((hm p.1).kronecker (hN p.1 p.2)).submatrix _
  obtain ⟨R,hR,hR',hR''⟩ := hcompress Z (combine M N) hc (combine_complete M N hm' hN')
  let out (p : Z) := read p.1 p.2
  refine ⟨R,out,hR,hR',?_⟩
  intro ρ σ hd hrank
  apply (hR'' ρ σ hd hrank (fun p => ε < |out p - entropyD ρ σ|) (1/4) ?_).trans (by norm_num)
  intro a b hab heq
  rw [← heq]
  have ht : (a.mat ⊗ₖ b.mat).trace = 1 := by rw [trace_kronecker,a.trace_one,b.trace_one,mul_one]
  exact two_stages M N hm hN hm' hN' _ (a.posSemidef.kronecker b.posSemidef) ht
    (fun i => Near η (x i) a ∧ Near η (y i) b)
    (fun p => ε < |out p - entropyD a b|) (htomo a b)
    (fun i hi => hN'' i a b hab hi.1 hi.2)

def radius (r : ℕ) (κ ε : ℝ) := log (2040*exp 2*κ*r/ε)
def tolerance (r : ℕ) (κ ε : ℝ) := ε/(2040*κ*radius r κ ε)

theorem tune (hr : 2 ≤ r) (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1) :
    let b := radius r κ ε
    let t := tolerance r κ ε
    2 ≤ b ∧ 0 < t ∧ t ≤ 1 ∧ 68*κ*t ≤ 1 ∧
    340*κ*t*log (exp 2*r/t) ≤ ε/3 ∧ 0 ≤ log (r/t) ∧ log (r/t) ≤ 2*b := by
  intro b t
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 := zero_lt_one.trans_le hr'
  have hk0 := zero_lt_one.trans_le hk
  have hb : 2 ≤ b := by
    unfold b radius
    rw [le_log_iff_exp_le (by positivity), le_div_iff₀ he]
    calc
      _ ≤ exp 2 * 1 := mul_le_mul_of_nonneg_left he' (by positivity)
      _ ≤ exp 2 * (2040 * κ * r) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hk) hr'
      _ = _ := by ring
  have hb0 : 0 < b := by linarith
  have ht : 0 < t := div_pos he (by change 0 < 2040 * κ * b; positivity)
  have ht1 : t ≤ 1 := by
    change ε / (2040*κ*b) ≤ 1
    rw [div_le_one (by positivity)]
    nlinarith
  have heq : κ*t*b = ε/2040 := by
    change κ*(ε/(2040*κ*b))*b = _
    field_simp
  have ha : log (exp 2*r/t) ≤ 2*b := by
    rw [show exp 2*r/t = (2040*exp 2*κ*r/ε)*b by
      change exp 2*r/(ε/(2040*κ*b)) = _
      field_simp,
      log_mul (by positivity) hb0.ne']
    change b + log b ≤ _
    linarith only [log_le_self hb0.le]
  refine ⟨hb,ht,ht1,?_,?_,log_nonneg ((le_div_iff₀ ht).mpr (by linarith)),?_⟩
  · nlinarith only [heq,he',mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ κ*t)]
  · linarith only [heq,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ κ*t)]
  · apply le_trans _ ha
    apply log_le_log (by positivity)
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hr0.le (one_le_exp (by norm_num))) ht.le

lemma variance_scale (hk : 1 ≤ κ) :
    2*(4/exp 1^2+log (exp 1+κ)^2)+3*κ ≤ 43*κ := by
  have ha : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have hb : 4 / exp 1 ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h : 0 < exp 1 + κ := by linarith
  have hc := log_le_self (sqrt_nonneg (exp 1+κ))
  rw [log_sqrt h.le] at hc
  have hd := log_nonneg (show 1 ≤ exp 1 + κ by linarith)
  have hs := pow_le_pow_left₀ (by positivity) hc 2
  rw [sq_sqrt h.le] at hs
  linarith only [hs,hb,exp_one_lt_d9,hk]

def second (r : ℕ) (κ ε t : ℝ) :=
  144*(2*(4/exp 1^2+log (exp 1+κ)^2)+68*t*log (r/t)^2+3*κ)/ε^2

theorem budget (hr : 2 ≤ r) (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1)
    (C : ℝ) (hm : (m:ℝ) ≤ C*r^2/tolerance r κ ε) :
    (m:ℝ) + (⌈second r κ ε (tolerance r κ ε)⌉₊:ℝ) ≤
      (2040*C+20)*κ*r^2*radius r κ ε/ε + 6193*κ/ε^2 := by
  let b := radius r κ ε
  let t := tolerance r κ ε
  obtain ⟨hb,ht,_,_,_,hl,hl'⟩ := tune hr hk he he'
  change 2 ≤ b at hb
  change 0 < t at ht
  have hb0 : 0 < b := by linarith
  have hk0 := zero_lt_one.trans_le hk
  have hm' : (m:ℝ) ≤ 2040*C*κ*r^2*b/ε := by
    apply hm.trans_eq
    change C*r^2/(ε/(2040*κ*b)) = _
    field_simp
  have heq : κ*t*b = ε/2040 := by
    change κ*(ε/(2040*κ*b))*b = _
    field_simp
  have hx : t*b^2 ≤ ε*b/2040 := by
    calc
      _ ≤ κ*(t*b^2) := le_mul_of_one_le_left (by positivity) hk
      _ = _ := by linear_combination b*heq
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' 2) ht.le
  change t*log (r/t)^2 ≤ t*(2*b)^2 at hv
  have hc : 0 < second r κ ε t := by unfold second; positivity
  have hn : (⌈second r κ ε t⌉₊:ℝ) ≤ 20*b/ε+6193*κ/ε^2 := by
    apply (Nat.ceil_lt_add_one hc.le).le.trans
    unfold second
    rw [show 20*b/ε+6193*κ/ε^2 = (20*ε*b+6193*κ)/ε^2 by field_simp,
      div_add_one (by positivity : ε^2 ≠ 0),div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [variance_scale hk,hx,hv,mul_pos he hb0,hk,he,he']
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hfac : 20*b/ε ≤ 20*κ*r^2*b/ε := by
    apply div_le_div_of_nonneg_right _ he.le
    apply mul_le_mul_of_nonneg_right _ hb0.le
    nlinarith only [hk,hr',mul_le_mul_of_nonneg_left (show 1 ≤ (r:ℝ)^2 by nlinarith) hk0.le]
  apply (add_le_add hm' hn).trans
  change _ ≤ (2040*C+20)*κ*r^2*b/ε + 6193*κ/ε^2
  apply (add_le_add le_rfl (add_le_add hfac le_rfl)).trans_eq
  ring
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.LinearizationAlg
