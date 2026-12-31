module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Rotation
public import Mathlib.Data.Int.Interval
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Optimum

@[expose] public section
noncomputable section

/-! ## Dictionary -/

/-! ## Net -/

open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ} {L e : ℝ}

structure Query (n : ℕ) (L e : ℝ) where
  x : Fin n → ℝ
  a : ℝ
  oracle : Oracle x a L
  U : Rotation n
  w : Fin n → ℝ
  ball : radiusSq w ≤ (n:ℝ)^2
  t : ℝ
  pos : 0 < t
  cost : growth x t ≤ n*(L+optimum L+e)/2
  margin_le : distortion x t + margin L e n ≤ water x a
  lower : 1-Real.exp (-L) ≤ mass x t
  bound : 1-Real.exp (-L) ≤ t*n

abbrev Label (n : ℕ) := Option (Fin n) × Option (Fin n)

namespace Query
variable (A : Query n L e)

def row (i : Fin n) := A.U.symm (EuclideanSpace.single i 1)

theorem row_norm (i : Fin n) : ‖A.row i‖ = 1 := by
  rw [row,LinearIsometryEquiv.norm_map,PiLp.norm_single,Real.norm_eq_abs,abs_one]

theorem row_apply (i : Fin n) (v : Space n) :
    A.U v i = ∑ j, A.row i j * v j := by
  have hh := A.U.inner_map_map (A.row i) v
  rw [row,A.U.apply_symm_apply,EuclideanSpace.inner_single_left] at hh
  simpa [row,PiLp.inner_apply,Real.inner_apply,mul_comm] using hh

def data : Label n → ℝ
  | (none,none) => weighted A.x A.w A.t
  | (none,some j) => A.x j
  | (some i,none) => A.w i
  | (some i,some j) => A.row i j

theorem w_bound (i : Fin n) : |A.w i| ≤ n := by
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [sq_abs]
  exact (Finset.single_le_sum (f:=fun j => (A.w j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans A.ball

theorem data_bound (u : Label n) : |A.data u| ≤ (n:ℝ)^3 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast
    (show 0 < n by exact_mod_cast A.oracle.dim))
  have hm : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ hn (by decide)
  rcases u with ⟨_|i,_|j⟩
  · have hp : 0 ≤ weighted A.x A.w A.t := by
      unfold weighted
      exact Finset.sum_nonneg (fun i _ => by have := A.oracle.nonneg i; have := A.pos; positivity)
    rw [data,abs_of_nonneg hp]
    have hb := weighted_le (w := A.w) A.pos A.oracle.nonneg A.oracle.max
    exact (hb.1.trans hb.2).trans
      ((mul_le_mul_of_nonneg_left A.ball (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))
  · rw [data,abs_of_nonneg (A.oracle.nonneg j)]
    exact (A.oracle.max j).trans hm
  · exact (A.w_bound i).trans hm
  · rw [data,← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le (A.row i) j).trans (A.row_norm i).le).trans (hn.trans hm)

def excess (v : Space n) := loss A.x A.w (A.U v) - weighted A.x A.w A.t

theorem row_diff {B : Query n L e} {d : ℝ}
    (hd : ∀ u, |A.data u - B.data u| ≤ d)
    (v : Space n) (hv : ‖v‖ ≤ (n:ℝ)^3) (i : Fin n) :
    |A.U v i - B.U v i| ≤ (n:ℝ)^4*d := by
  rw [row_apply,row_apply,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, d*n^3 := by
      apply Finset.sum_le_sum
      intro j _
      rw [← sub_mul,abs_mul]
      have hh : |A.row i j-B.row i j| ≤ d := hd (some i,some j)
      exact mul_le_mul hh ((show |v j| ≤ ‖v‖ by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v j).trans hv)
        (abs_nonneg _) ((abs_nonneg _).trans hh)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem residual_bound (v : Space n) (hv : ‖v‖ ≤ (n:ℝ)^3) (i : Fin n) :
    |A.w i - A.U v i| ≤ 2*(n:ℝ)^3 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from (by exact_mod_cast A.oracle.dim : 0 < n))
  have hu : |A.U v i| ≤ (n:ℝ)^3 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (A.U v) i).trans ((A.U.norm_map v).le.trans hv)
  linarith [abs_sub (A.w i) (A.U v i),A.w_bound i,le_self_pow₀ hn (by decide : 3 ≠ 0)]

theorem coordinate {B : Query n L e} {d : ℝ} (hp : 0 ≤ d)
    (hd : ∀ u, |A.data u - B.data u| ≤ d)
    (v : Space n) (hv : ‖v‖ ≤ (n:ℝ)^3) (i : Fin n) :
    |A.x i*(A.w i-A.U v i)^2-B.x i*(B.w i-B.U v i)^2| ≤ 12*(n:ℝ)^8*d := by
  let r := A.w i-A.U v i
  let t := B.w i-B.U v i
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from (by exact_mod_cast A.oracle.dim : 0 < n))
  have hr : |r| ≤ 2*(n:ℝ)^3 := A.residual_bound v hv i
  have ht : |t| ≤ 2*(n:ℝ)^3 := B.residual_bound v hv i
  have hd' : |r-t| ≤ 2*(n:ℝ)^4*d := by
    rw [show r-t = (A.w i-B.w i)-(A.U v i-B.U v i) by unfold r t; ring]
    have h : |A.w i-B.w i| ≤ d := hd (some i,none)
    linarith [abs_sub (A.w i-B.w i) (A.U v i-B.U v i),A.row_diff hd v hv i,
      mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n:=4)) hp]
  have hs : |r+t| ≤ 4*(n:ℝ)^3 := by linarith [abs_add_le r t]
  have hx : |A.x i - B.x i| ≤ d := hd (none,some i)
  have hy : |B.x i| ≤ n := by rw [abs_of_nonneg (B.oracle.nonneg i)]; exact B.oracle.max i
  change |A.x i*r^2-B.x i*t^2| ≤ _
  rw [show A.x i*r^2-B.x i*t^2 = (A.x i-B.x i)*r^2+B.x i*((r-t)*(r+t)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_mul,abs_mul]
  have h1 := mul_le_mul hx (pow_le_pow_left₀ (abs_nonneg _) hr 2) (sq_nonneg _) hp
  have h2 := mul_le_mul hy (mul_le_mul hd' hs (abs_nonneg _) (by positivity))
    (by positivity) (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide : 6 ≤ 8)) hp]

theorem transfer {B : Query n L e} {d : ℝ} (hp : 0 ≤ d)
    (hd : ∀ u, |A.data u - B.data u| ≤ d)
    (v : Space n) (hv : ‖v‖ ≤ (n:ℝ)^3) :
    A.excess v ≤ B.excess v + 13*(n:ℝ)^9*d := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from (by exact_mod_cast A.oracle.dim : 0 < n))
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (le_abs_self _).trans (A.coordinate hp hd v hv i))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have h0 : |weighted A.x A.w A.t-weighted B.x B.w B.t| ≤ d := hd (none,none)
  unfold excess loss
  linarith [(abs_le.mp h0).1,mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n:=9)) hp]

end Query

/-- All directions, source vectors and spectra are covered by the same finite
set of representatives. Only the coefficients, not the test thresholds as
functions of the metric, need bounded ranges. -/
def binCount (n : ℕ) (d : ℝ) := ⌊2*(n:ℝ)^3/d⌋₊ + 1

theorem query_net (n : ℕ) (L e : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ S : Finset (Query n L e), S.card ≤ (binCount n d)^((n+1)^2) ∧
      ∀ A : Query n L e, ∃ B ∈ S, ∀ v : Space n, ‖v‖ ≤ (n:ℝ)^3 →
        A.excess v ≤ B.excess v+13*(n:ℝ)^9*d := by
  classical
  let Y := Query n L e
  let X := Label n → Fin (binCount n d)
  let H (A : Y) (u : Label n) := (A.data u + n^3)/d
  have hh (A : Y) (u : Label n) : ⌊H A u⌋₊ < binCount n d := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (A.data_bound u)).2]) hd.le
  let label (A : Y) : X := fun u => ⟨_,hh A u⟩
  let Z := Set.range label
  let choose (i : Z) := i.property.choose
  refine ⟨Finset.univ.image choose,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    apply (Fintype.card_le_of_injective (fun i : Z => (i:X)) Subtype.val_injective).trans
    simp [X,Label,sq]
  · intro A
    let i : Z := ⟨label A,A,rfl⟩
    refine ⟨choose i,Finset.mem_image_of_mem choose (Finset.mem_univ i),?_⟩
    apply A.transfer hd.le
    intro u
    have h0 (B : Y) : 0 ≤ H B u :=
      div_nonneg (by linarith [(abs_le.mp (B.data_bound u)).1]) hd.le
    have he : ⌊H (choose i) u⌋₊ = ⌊H A u⌋₊ :=
      congrArg (fun f : X => (f u).val) i.property.choose_spec
    have ha := Nat.lt_floor_add_one (H A u)
    have hb := Nat.lt_floor_add_one (H (choose i) u)
    have hc := Nat.floor_le (h0 A)
    have hf := Nat.floor_le (h0 (choose i))
    rw [he] at hb hf
    have hg : H A u-H (choose i) u ≤ 1 ∧ H (choose i) u-H A u ≤ 1 :=
      ⟨by linarith,by linarith⟩
    unfold H at hg
    rw [← sub_div,← sub_div,div_le_iff₀ hd,div_le_iff₀ hd] at hg
    exact abs_le.mpr ⟨by linarith [hg.2],by linarith [hg.1]⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Dictionary -/

open MeasureTheory ProbabilityTheory WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {n : ℕ} {L e K q : ℝ}

def Grid (K : ℝ) (n : ℕ) := {m : Fin (⌊10*K*n^2⌋₊+1) // variance K n m ≤ 2*n^2}

noncomputable instance (K : ℝ) (n : ℕ) : Fintype (Grid K n) := by
  classical
  unfold Grid
  infer_instance

theorem grid_exact (hk : 5 ≤ K) (hn : 1 ≤ (n:ℝ)) (m : ℕ)
    (hm : variance K n m ≤ 2*n^2) :
    ∃ i : Grid K n, i.val.val = m := by
  have hi := Nat.le_floor (variance_index hk hn hm)
  exact ⟨⟨⟨m,Nat.lt_succ_of_le hi⟩,hm⟩,rfl⟩

def rowLaw (n N : ℕ) := Measure.pi (fun _ : Fin N => stdGaussian (Space n))
instance (n N : ℕ) : IsProbabilityMeasure (rowLaw n N) := by unfold rowLaw; infer_instance

abbrev Draws (K : ℝ) (n N : ℕ) := Grid K n → Fin N → Space n
def ensemble (K : ℝ) (n N : ℕ) := Measure.pi (fun _ : Grid K n => rowLaw n N)
instance (K : ℝ) (n N : ℕ) : IsProbabilityMeasure (ensemble K n N) := by
  unfold ensemble; infer_instance

def code {N : ℕ} (X : Draws K n N) : Finset (Space n) := by
  classical
  exact insert 0 (Finset.univ.image (fun z : Grid K n × Fin N =>
    Real.sqrt (variance K n z.1.val) • X z.1 z.2))

theorem code_card {N : ℕ} (X : Draws K n N) :
    (code X).card ≤ (⌊10*K*n^2⌋₊+1)*N+1 := by
  unfold code
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_right
  simpa using Fintype.card_le_of_injective (fun i : Grid K n => i.val) Subtype.val_injective

theorem row_failure {N : ℕ} (i : Grid K n) {E : Set (Space n)} (hm : MeasurableSet E)
    {p : ℝ} (hp : p ≤ (stdGaussian (Space n)).real E) :
    (ensemble K n N).real {X | ∀ j, X i j ∉ E} ≤ Real.exp (-p*N) := by
  let G := Set.pi (Set.univ : Set (Fin N)) (fun _ => Eᶜ)
  have hg : MeasurableSet G := MeasurableSet.pi (Set.to_countable _) (fun _ _ => hm.compl)
  have hh : {X : Draws K n N | ∀ j, X i j ∉ E} = (fun X => X i) ⁻¹' G := by
    ext X; simp [G,Set.mem_pi]
  rw [hh,measureReal_def,ensemble,← Measure.map_apply (by fun_prop) hg,
    (measurePreserving_eval (fun _ : Grid K n => rowLaw n N) i).map_eq,rowLaw,Measure.pi_pi]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  change ((stdGaussian (Space n)).real Eᶜ)^N ≤ _
  have hb : (stdGaussian (Space n)).real Eᶜ ≤ Real.exp (-p) := by
    rw [measureReal_compl hm,probReal_univ]
    linarith [Real.add_one_le_exp (-p)]
  rw [mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ measureReal_nonneg hb _

def big (n : ℕ) (q : ℝ) := {z : Space n | (n:ℝ)^3 < ‖Real.sqrt q • z‖}

theorem big_tail (hq : 0 < q) (hu : q ≤ 2*(n:ℝ)^2) (hn : 0 < (n:ℝ)) :
    (stdGaussian (Space n)).real (big n q) ≤ Real.exp (n/2-(n:ℝ)^4/8) := by
  have hh := (penalty_mean n).1
  have hm : MeasurableSet (big n q) := measurableSet_lt measurable_const (by fun_prop)
  have hg : (law n).map (toLp 2) = stdGaussian (Space n) := map_pi_eq_stdGaussian
  let T := (n:ℝ)^4/8-n/2
  have he := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (Real.exp_pos _).le) hh (Real.exp T)
  rw [← hg,measureReal_def,Measure.map_apply (by fun_prop) hm]
  have hs : (toLp 2) ⁻¹' big n q ⊆ {x | Real.exp T ≤ penalty x} := by
    intro x hx
    change (n:ℝ)^3 < ‖Real.sqrt q • (toLp 2 x : Space n)‖ at hx
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hq)] at hx
    have hk := pow_le_pow_left₀ (by positivity) hx.le 2
    rw [mul_pow,Real.sq_sqrt hq.le,EuclideanSpace.real_norm_sq_eq] at hk
    change ((n:ℝ)^3)^2 ≤ q*radiusSq x at hk
    have hp : 0 ≤ radiusSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hx' : (n:ℝ)^4/2 ≤ radiusSq x := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(n:ℝ)^2)
      linarith [mul_le_mul_of_nonneg_right hu hp]
    change Real.exp T ≤ Real.exp (radiusSq x/4-n/2)
    exact Real.exp_le_exp.mpr (by unfold T; linarith)
  apply le_trans (measureReal_mono (μ:=law n) hs)
  rw [show n/2-(n:ℝ)^4/8 = -T by unfold T; ring,Real.exp_neg,← one_div,
    le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact he.trans (penalty_mean n).2

def useful (A : Query n L e) (q : ℝ) :=
  {z : Space n | A.excess (Real.sqrt q • z) ≤ 0} \ big n q

theorem useful_measurable (A : Query n L e) (q : ℝ) : MeasurableSet (useful A q) := by
  apply MeasurableSet.diff
  · exact measurableSet_le (by unfold Query.excess loss; fun_prop) measurable_const
  · exact measurableSet_lt measurable_const (by fun_prop)

theorem useful_probability (A : Query n L e) (hq : 0 < q) (hu : q ≤ 2*(n:ℝ)^2) :
    (law n).real {x | (∑ i, A.x i*(A.w i-Real.sqrt q*x i)^2) ≤ weighted A.x A.w A.t}
      - Real.exp (n/2-(n:ℝ)^4/8) ≤ (stdGaussian (Space n)).real (useful A q) := by
  let E := {z : Space n | loss A.x A.w (Real.sqrt q • z) ≤ weighted A.x A.w A.t}
  have hm : MeasurableSet E := measurableSet_le (by unfold loss; fun_prop) measurable_const
  have hg : (law n).map (toLp 2) = stdGaussian (Space n) := map_pi_eq_stdGaussian
  have hu' : useful A q = A.U ⁻¹' E \ big n q := by
    ext z; simp [useful,E,Query.excess]
  rw [hu']
  apply le_trans _ (le_measureReal_sdiff (μ:=stdGaussian (Space n)))
  apply sub_le_sub _ (big_tail hq hu A.oracle.dim)
  rw [measureReal_def,measureReal_def,← Measure.map_apply A.U.continuous.measurable hm,
    stdGaussian_map,← hg,Measure.map_apply (by fun_prop) hm]
  exact le_rfl


def floorMass (L : ℝ) := 1-Real.exp (-L)
def fallback (n : ℕ) (L K : ℝ) :=
  (n+n/floorMass L)*(2*Real.exp (-3*K*n)*n)

def success (L e : ℝ) (n : ℕ) :=
  (1-Real.exp (-(e/32)^2*floorMass L/2)-Real.exp (-28*(e/32)^2*n))*
    Real.exp (-(n*(L+optimum L+e)/2)-32*(e/32)*n) - Real.exp (n/2-(n:ℝ)^4/8)

theorem floorMass_pos (h : 0 < L) : 0 < floorMass L :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))

theorem query_hit (A : Query n L e) (hk : 5 ≤ K) (he : 0 < e) (hu : e < 1/4)
    (hn : 1 ≤ (n:ℝ)) (hh : 1/n ≤ e/32) (hp : 0 < success L e n) :
    A.excess 0 ≤ fallback n L K ∨
      ∃ i : Grid K n, success L e n ≤
        (stdGaussian (Space n)).real (useful A (variance K n i.val)) := by
  have hm := floorMass_pos A.oracle.budget
  have hs := A.pos
  have h0 := A.oracle.dim
  rcases atom_cover (K:=K) A.x A.w A.oracle.nonneg A.oracle.max A.pos A.ball
    (hm.trans_le A.lower) hn hh (by linarith) with hf|⟨m,hq,hp'⟩
  · left
    have hb : 1/A.t ≤ n/floorMass L := by
      rw [div_le_div_iff₀ hs hm,mul_comm (n:ℝ)]
      exact (one_mul (floorMass L)).le.trans A.bound
    simp only [Query.excess,loss,map_zero,PiLp.zero_apply,sub_zero,fallback]
    linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2*Real.exp (-3*K*n)*n)]
  · right
    obtain ⟨i,hi⟩ := grid_exact hk hn m hq
    refine ⟨i,?_⟩
    rw [hi]
    apply le_trans _ (useful_probability A (variance_pos K n m) hq)
    unfold success
    apply sub_le_sub _ le_rfl
    apply le_trans _ hp'
    unfold success at hp
    have hc : 0 ≤ 1-Real.exp (-(e/32)^2*floorMass L/2)-Real.exp (-28*(e/32)^2*n) := by
      by_contra! h
      exact (sub_neg_of_lt ((mul_neg_of_neg_of_pos h (Real.exp_pos _)).trans
        (Real.exp_pos _))).not_ge hp.le
    apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith [A.cost])) (by positivity) _
    · have hb : floorMass L ≤ mass A.x A.t := A.lower
      have hlog := Real.exp_le_exp.mpr (show -(e/32)^2*mass A.x A.t/2 ≤
        -(e/32)^2*floorMass L/2 by
          linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (e/32))])
      linarith
    · have hb : floorMass L ≤ mass A.x A.t := A.lower
      have hlog := Real.exp_le_exp.mpr (show -(e/32)^2*mass A.x A.t/2 ≤
        -(e/32)^2*floorMass L/2 by
          linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (e/32))])
      linarith

def Miss (A : Query n L e) (K : ℝ) (N : ℕ) : Set (Draws K n N) :=
  {X | ¬ ∃ v ∈ code X, ‖v‖ ≤ (n:ℝ)^3 ∧ A.excess v ≤ fallback n L K}

theorem miss_bound (A : Query n L e) (hk : 5 ≤ K) (he : 0 < e) (hu : e < 1/4)
    (hn : 1 ≤ (n:ℝ)) (hh : 1/n ≤ e/32) (hp : 0 < success L e n) (N : ℕ) :
    (ensemble K n N).real (Miss A K N) ≤ Real.exp (-success L e n*N) := by
  have hb : 0 ≤ fallback n L K := by
    have := floorMass_pos A.oracle.budget
    unfold fallback; positivity
  rcases query_hit A hk he hu hn hh hp with hz|⟨i,hi⟩
  · have hx : Miss A K N = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro X h
      exact h ⟨0,by simp [code],by rw [norm_zero]; positivity,hz⟩
    rw [hx,measureReal_empty]; positivity
  apply le_trans _ (row_failure i (useful_measurable _ _) hi)
  refine measureReal_mono ?_
  intro X hX j hj
  have hm : Real.sqrt (variance K n i.val) • X i j ∈ code X := by
    classical
    unfold code
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (i,j))
  exact hX ⟨_,hm,le_of_not_gt hj.2,hj.1.trans hb⟩

def Covers (C : Finset (Space n)) (L e z : ℝ) :=
  ∀ A : Query n L e, ∃ v ∈ C, A.excess v ≤ z

theorem coverage (L e K : ℝ) (N : ℕ) (hk : 5 ≤ K) (he : 0 < e) (hu : e < 1/4)
    (hn : 1 ≤ (n:ℝ)) (hh : 1/n ≤ e/32) (hp : 0 < success L e n) {d : ℝ} (hd : 0 < d) :
    (ensemble K n N).real {X | ¬ Covers (code X) L e (fallback n L K+13*(n:ℝ)^9*d)} ≤
      (binCount n d:ℝ)^((n+1)^2)*Real.exp (-success L e n*N) := by
  obtain ⟨S,hS,hnet⟩ := query_net n L e hd
  apply le_trans _ ((measureReal_biUnion_finset_le (μ:=ensemble K n N) S (fun A => Miss A K N)).trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro X hX
    by_contra h
    apply hX
    intro A
    obtain ⟨B,hB,hab⟩ := hnet A
    have hm : X ∉ Miss B K N := fun h' => h (Set.mem_biUnion hB h')
    obtain ⟨v,hv,hv',he'⟩ := not_not.mp hm
    exact ⟨v,hv,(hab v hv').trans (add_le_add_left he' _)⟩
  · apply le_trans (Finset.sum_le_sum (s:=S) (fun A _ => miss_bound A hk he hu hn hh hp N))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)


theorem covers_good {C : Finset (Space n)} {z r : ℝ} (hn : 0 < (n:ℝ))
    (hr : 0 < r) (he : 0 < e) (hu : e < 1/4)
    (hc : 0 ∈ C) (hz : 0 ≤ z) (hcover : Covers C (scale*r) e z)
    (hm : z+8*n*Real.exp (n/2-(n:ℝ)^2/8) ≤ n*margin (scale*r) e n) :
    Good r 0 C := by
  intro x a hx ht ha hrate U
  have ho : Oracle x a (scale*r) := ⟨hn,ha,mul_pos scale_pos hr,hx,ht,hrate⟩
  obtain ⟨t,hs,hcost,hdist,hlo,hb⟩ := ho.inflated he (by linarith)
  let H := 8*n*Real.exp (n/2-(n:ℝ)^2/8)
  have hp : 0 < H := by unfold H; positivity
  let f (w : Fin n → ℝ) := weighted x w t+z+H*penalty w
  have hw := (mean_weighted x t).1
  have hpen := (penalty_mean n).1.const_mul H
  have hint : Integrable f (law n) := (hw.add (integrable_const z)).add hpen
  refine ⟨f,hint,?_,?_⟩
  · intro w
    by_cases h : radiusSq w ≤ (n:ℝ)^2
    · obtain ⟨v,hv,hv'⟩ := hcover ⟨x,a,ho,U,w,h,t,hs,hcost,hdist,hlo,hb⟩
      change loss x w (U v)-weighted x w t ≤ z at hv'
      exact ⟨v,hv,by unfold f; linarith [show 0 ≤ H*penalty w by unfold penalty; positivity]⟩
    · refine ⟨0,hc,?_⟩
      simp only [map_zero,loss,PiLp.zero_apply,sub_zero]
      apply (weighted_le (w:=w) hs hx ho.max).2.trans
      have hpos : 0 ≤ weighted x w t := Finset.sum_nonneg
        (fun i _ => by have := hx i; positivity)
      have hk : 0 ≤ weighted x w t+z := add_nonneg hpos hz
      apply le_add_of_nonneg_of_le hk
      unfold H penalty
      rw [mul_assoc,← Real.exp_add,show n/2-(n:ℝ)^2/8+(radiusSq w/4-n/2) =
        radiusSq w/4-(n:ℝ)^2/8 by ring]
      have hpen' : radiusSq w ≤ 8*Real.exp (radiusSq w/4-(n:ℝ)^2/8) := by
        linarith [Real.add_one_le_exp (radiusSq w/4-(n:ℝ)^2/8)]
      linarith [mul_le_mul_of_nonneg_left hpen' hn.le]
  · change ∫ w, weighted x w t+z+H*penalty w ∂law n ≤ n*(water x a+0)
    have hq : Integrable (fun w => weighted x w t+z) (law n) := hw.add (integrable_const z)
    rw [integral_add hq hpen,integral_add hw (integrable_const _),integral_const,
      probReal_univ,one_smul,(mean_weighted x t).2,integral_const_mul]
    change z+H ≤ _ at hm
    rw [distortion,← le_sub_iff_add_le,div_le_iff₀ hn] at hdist
    linarith [mul_le_mul_of_nonneg_left (penalty_mean n).2 hp.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Slack -/

open MeasureTheory ProbabilityTheory Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
variable {L e K r : ℝ} {n : ℕ}

theorem optimum_pos (hL : 0 < L) : 0 < optimum L := by
  have hm := (mu_spec hL).1
  rw [optimum_eq hL]
  exact add_pos_of_nonneg_of_pos (K_nonneg (admissible hm).epsilon) (mul_pos (sub_pos.mpr hm) hL)

theorem eventually_exp (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k ≤ Real.exp (a*n) := by
  have ht : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul (C/a^k)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change C/a^k*((a*n)^k*Real.exp (-(a*n))) < 1 at hn
  rw [Real.exp_neg,mul_pow,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (by positivity),
    ← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at hn
  exact hn.le

theorem large (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

def baseRate (L : ℝ) := (L+optimum L)/2
def count (L e : ℝ) (n : ℕ) := ⌈Real.exp (n*(baseRate L+3*e))⌉₊

theorem success_lower (hL : 0 < L) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(baseRate L+2*e)*n) ≤ success L e n := by
  let c := 1-Real.exp (-(e/32)^2*floorMass L/2)
  have hf := floorMass_pos hL
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by simp; positivity) hf) (by norm_num)))
  filter_upwards [large 1,large (8*(baseRate L+2*e+1/2)),
    eventually_exp (2/c) 0 (by positivity : 0 < 28*(e/32)^2),
    eventually_exp (4/c) 0 (by positivity : 0 < e/2)] with n hn hb h₁ h₂
  simp only [pow_zero,mul_one] at h₁ h₂
  have hu : Real.exp (-28*(e/32)^2*n) ≤ c/2 := by
    rw [show -28*(e/32)^2*n = -(28*(e/32)^2*n) by ring,Real.exp_neg,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_le_iff₀ hc).mp h₁]
  have ht : Real.exp (n/2-(n:ℝ)^4/8) ≤ Real.exp (-(baseRate L+2*e)*n) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) n),
      pow_le_pow_right₀ hn (by decide : 2 ≤ 4)]
  have hk : 2*Real.exp (-(baseRate L+2*e)*n) ≤
      (c-Real.exp (-28*(e/32)^2*n))*Real.exp (-(n*(L+optimum L+e)/2)-32*(e/32)*n) := by
    rw [show -(n*(L+optimum L+e)/2)-32*(e/32)*n =
      -(baseRate L+2*e)*n+e/2*n by unfold baseRate; ring,Real.exp_add,← mul_assoc]
    rw [mul_right_comm (c-Real.exp _)]; apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [(div_le_iff₀ hc).mp h₂,
      mul_le_mul_of_nonneg_right hu (Real.exp_pos (e/2*n)).le]
  unfold success
  unfold c at hk
  linarith

theorem log_two_strict : 3/5 < Real.log 2 := by
  have h := Real.lt_log_one_add_of_pos (by norm_num : (0:ℝ) < 1/4)
  have hb := Real.log_lt_log (by norm_num : (0:ℝ) < (1+1/4)^3)
    (by norm_num : (1+(1:ℝ)/4)^3 < 2)
  rw [Real.log_pow] at hb
  norm_num at hb
  linarith

theorem enough_bits (hL : 0 < L) (he : 0 < e) (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, (((⌊10*K*n^2⌋₊+1)*count L e n+1:ℕ):ℝ) ≤
      Real.exp (n*(baseRate L+5*e*Real.log 2)) := by
  have hd : 0 < 5*e*Real.log 2-3*e := by nlinarith [log_two_strict]
  filter_upwards [large 1,eventually_exp (20*K+3) 2 hd] with n hn h
  let R := Real.exp (n*(baseRate L+3*e))
  have hb : 1 ≤ R := Real.one_le_exp_iff.mpr (by
    have := optimum_pos hL; unfold baseRate; positivity)
  have hc : (count L e n:ℝ) ≤ 2*R := by
    have hh : (count L e n:ℝ) < R+1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ R)
    linarith
  rw [show n*(baseRate L+5*e*Real.log 2) =
    (5*e*Real.log 2-3*e)*n+n*(baseRate L+3*e) by ring,Real.exp_add]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  have ha := Nat.floor_le (by positivity : 0 ≤ 10*K*n^2)
  have hh := mul_le_mul (add_le_add_left ha 1) hc (Nat.cast_nonneg _) (by positivity)
  change _ ≤ _*R
  linarith [le_self_pow₀ hn (by decide : 2 ≠ 0),mul_le_mul_of_nonneg_right
    (show 1 ≤ (n:ℝ)^2 from one_le_pow₀ hn) (by linarith : 0 ≤ R)]


theorem margin_eventually (hL : 0 < L) (he : 0 < e) (hk : 2*L < K) :
    ∀ᶠ n : ℕ in atTop, fallback n L K+13*(n:ℝ)^9*Real.exp (-K*n)+
      8*n*Real.exp (n/2-(n:ℝ)^2/8) ≤ n*margin L e n := by
  let c := e*floorMass L/2
  let M := 2*(1+1/floorMass L)+21
  have hf := floorMass_pos hL
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [large 1,large (8*(K+1/2)),eventually_exp (M/c) 9 (sub_pos.mpr hk)]
    with n hn ht h
  have hp := Nat.cast_nonneg (α:=ℝ) n
  have hn' : 0 < (n:ℝ) := by linarith
  have hf' : fallback n L K ≤ 2*(1+1/floorMass L)*n^9*Real.exp (-K*n) := by
    rw [fallback,show (n+n/floorMass L)*(2*Real.exp (-3*K*n)*n) =
      2*(1+1/floorMass L)*n^2*Real.exp (-3*K*n) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hn (by decide : 2 ≤ 9)) (by positivity))
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  have hu : 8*n*Real.exp (n/2-(n:ℝ)^2/8) ≤ 8*n^9*Real.exp (-K*n) :=
    mul_le_mul (by linarith [le_self_pow₀ hn (by decide : 9 ≠ 0)])
      (Real.exp_le_exp.mpr (by nlinarith)) (by positivity) (by positivity)
  apply le_trans (b := M*n^9*Real.exp (-K*n)) (by unfold M; linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at h
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-K*n)).le
  rw [mul_right_comm (Real.exp _) c,← Real.exp_add,
    show (K-2*L)*n+ -K*n = -2*L*n by ring] at hh
  apply hh.trans
  unfold c floorMass margin
  exact le_of_eq (by field_simp)

theorem small_failure (hL : 0 < L) (he : 0 < e) (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      (binCount n (Real.exp (-K*n)):ℝ)^((n+1)^2)*Real.exp (-success L e n*count L e n)
      ≤ Real.exp (-(n:ℝ)) := by
  filter_upwards [large 1,eventually_exp 3 3 (by norm_num : (0:ℝ) < 1),
    eventually_exp (4*(K+1)+1) 3 he,success_lower hL he] with n hn h₁ h₂ h₃
  have hp := Nat.cast_nonneg (α:=ℝ) n
  have hh : (binCount n (Real.exp (-K*n)):ℝ) ≤ Real.exp ((K+1)*n) := by
    rw [binCount,Nat.cast_add,Nat.cast_one,show (K+1)*n = n+K*n by ring,Real.exp_add]
    have hb := Nat.floor_le (by positivity : 0 ≤ 2*(n:ℝ)^3/Real.exp (-K*n))
    rw [show -K*n = -(K*n) by ring,Real.exp_neg,div_inv_eq_mul] at hb ⊢
    rw [one_mul] at h₁
    have hd := Real.one_le_exp_iff.mpr (mul_nonneg hk.le hp)
    linarith [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (K*n)).le,
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn (n:=3)) hd]
  have hv : Real.exp (e*n) ≤ success L e n*count L e n := by
    have hcount : Real.exp (n*(baseRate L+3*e)) ≤ count L e n := Nat.le_ceil _
    rw [show e*n = -(baseRate L+2*e)*n+n*(baseRate L+3*e) by ring,Real.exp_add]
    exact mul_le_mul h₃ hcount (by positivity) ((Real.exp_pos _).le.trans h₃)
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hh _) (by positivity))
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  have hh' : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (K+1)*n),
    le_self_pow₀ hn (by decide : 3 ≠ 0)]


theorem base_eq (r : ℝ) : baseRate (scale*r) = (r+price r)*Real.log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold baseRate price scale
  field_simp

def Accept (r b η : ℝ) (C : Finset (Space n)) :=
  (C.card:ℝ) ≤ Real.exp (n*((r+b+η)*Real.log 2)) ∧ Good r 0 C

/-- The geometric variance grid with the printed count, slack and K.
The exceptional set is bounded in outer measure, avoiding measurability
assumptions about the uncountable family of metric tests. -/
theorem zero_slack_net (hr : 0 < r) (he : 0 < e) (hu : e < 1/4) :
    let L := scale*r
    let K := 4*L+5
    ∀ᶠ n : ℕ in atTop, (ensemble K n (count L e n)).real
      {X | ¬ Accept r (price r) (5*e) (code X)} ≤ Real.exp (-(n:ℝ)) := by
  let L := scale*r
  let K := 4*L+5
  have hl : 0 < L := mul_pos scale_pos hr
  have hk : 5 ≤ K := by unfold K; linarith
  have hp : 0 < K := by linarith
  filter_upwards [large 1, large (32/e),success_lower hl he,
    enough_bits hl he hp,margin_eventually hl he (by unfold K; linarith : 2*L < K),
    small_failure hl he hp] with n hn ht hs hc hm hf
  have hn' : 0 < (n:ℝ) := by linarith
  have hstep : 1/(n:ℝ) ≤ e/32 := by
    rw [div_le_div_iff₀ hn' (by norm_num)]
    linarith [(div_le_iff₀ he).mp ht]
  have hcov := coverage L e K (count L e n) hk he hu hn hstep
    ((Real.exp_pos _).trans_le hs) (Real.exp_pos (-K*n))
  apply le_trans _ (hcov.trans hf)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro X hx hgood
  apply hx
  constructor
  · rw [show (r+price r+5*e)*Real.log 2 = baseRate L+5*e*Real.log 2 by
      unfold L; rw [base_eq]; ring]
    exact (Nat.cast_le.mpr (code_card X)).trans hc
  · apply covers_good hn' hr he hu (by simp [code]) _ hgood hm
    have := floorMass_pos hl
    unfold fallback
    positivity

def ZeroSlack (r b : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Space n), Accept r b η C

theorem zero_achievable (hr : 0 < r) : ZeroSlack r (price r) := by
  intro η hη
  let e := min (η/5) (1/8)
  have he : 0 < e := by unfold e; positivity
  have hu : e < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
  have he' : 5*e ≤ η := by linarith [show e ≤ η/5 from min_le_left _ _]
  filter_upwards [large 1,zero_slack_net hr he hu] with n hn hf
  let L := scale*r
  let K := 4*L+5
  let N := count L e n
  have hx : ∃ X : Draws K n N, Accept r (price r) (5*e) (code X) := by
    by_contra! hh
    have hset : {X : Draws K n N | ¬ Accept r (price r) (5*e) (code X)} = Set.univ :=
      Set.eq_univ_of_forall hh
    change (ensemble K n N).real _ ≤ _ at hf
    rw [hset,probReal_univ] at hf
    exact (Real.exp_lt_one_iff.mpr (by linarith : -(n:ℝ) < 0)).not_ge hf
  obtain ⟨X,hx,hg⟩ := hx
  refine ⟨code X,hx.trans ?_,hg⟩
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
    (Real.log_pos (by norm_num)).le) (Nat.cast_nonneg _)

theorem ZeroSlack.additive {b : ℝ} (h : ZeroSlack r b) : Additive r b := by
  intro η hη
  filter_upwards [h η hη] with n hn
  obtain ⟨C,hc,hg⟩ := hn
  refine ⟨C,hc,?_⟩
  intro x a hx ht ha hrate U
  obtain ⟨f,hf,hv,hi⟩ := hg x a hx ht ha hrate U
  exact ⟨f,hf,hv,hi.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

def additivePrice (r : ℝ) := sInf {b | 0 ≤ b ∧ Additive r b}
def zeroPrice (r : ℝ) := sInf {b | 0 ≤ b ∧ ZeroSlack r b}

theorem operational (hr : 0 < r) :
    zeroPrice r = price r ∧ additivePrice r = price r ∧
    IsLeast {b | 0 ≤ b ∧ ZeroSlack r b} (price r) ∧
    IsLeast {b | 0 ≤ b ∧ Additive r b} (price r) := by
  have hz := zero_achievable hr
  have h0 : 0 ≤ price r :=
    (div_pos (optimum_pos (mul_pos scale_pos hr)) scale_pos).le
  have h1 : IsLeast {b | 0 ≤ b ∧ ZeroSlack r b} (price r) :=
    ⟨⟨h0,hz⟩,fun _ hb => additive_converse hr (ZeroSlack.additive hb.2)⟩
  have h2 : IsLeast {b | 0 ≤ b ∧ Additive r b} (price r) :=
    ⟨⟨h0,hz.additive⟩,fun _ hb => additive_converse hr hb.2⟩
  exact ⟨h1.csInf_eq,h2.csInf_eq,h1,h2⟩


/-- Reverse waterfilling exists in every positive dimension, including for
singular spectra. The oracle quantifier in Good is therefore never empty. -/
theorem water_level (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (ht : (∑ i, x i) = n)
    (hn : 0 < (n:ℝ)) (hL : 0 < L) : ∃! a, Oracle x a L := by
  obtain ⟨j,hj⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have hh := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => h i)
    linarith
  have hb (i : Fin n) : x i ≤ n :=
    (Finset.single_le_sum (f:=x) (fun k _ => hx k) (Finset.mem_univ i)).trans ht.le
  let u := x j/Real.exp (n*L)
  have hu : 0 < u := by unfold u; positivity
  have hul : u < x j := div_lt_self hj (Real.one_lt_exp_iff.mpr (by positivity))
  let f (a : ℝ) := ∑ i, atomRate a (x i)
  have ha {a : ℝ} (hp : 0 < a) (i : Fin n) :
      atomRate a (x i) = Real.log (max 1 (x i/a)) := by
    unfold atomRate
    split
    · rw [max_eq_left ((div_le_one hp).mpr (by assumption)),Real.log_one]
    · rw [max_eq_right ((one_le_div hp).mpr (by linarith))]
  have hf : ContinuousOn f (Set.Icc u n) := by
    have he : Set.EqOn f (fun a => ∑ i, Real.log (max 1 (x i/a))) (Set.Icc u n) :=
      fun a h => Finset.sum_congr rfl (fun i _ => ha (hu.trans_le h.1) i)
    apply ContinuousOn.congr _ he
    intro a h
    have hp := hu.trans_le h.1
    exact (show ContinuousAt (fun a => ∑ i, Real.log (max 1 (x i/a))) a by
      fun_prop (disch := first | exact hp.ne' | positivity)).continuousWithinAt
  have h1 : n*L ≤ f u := by
    have hr : atomRate u (x j) = n*L := by
      rw [ha hu,max_eq_right ((one_le_div hu).mpr hul.le)]
      unfold u
      rw [div_div_cancel₀ hj.ne',Real.log_exp]
    rw [← hr]
    exact Finset.single_le_sum (f:=fun i => atomRate u (x i))
      (fun i _ => rate_nonneg hu _) (Finset.mem_univ j)
  have h2 : f n ≤ n*L := by
    have hi (i : Fin n) : atomRate n (x i) = 0 := by simp [atomRate,hb]
    rw [show f n = 0 by simp [f,hi]]
    positivity
  obtain ⟨a,hpa,he⟩ := intermediate_value_Icc' (hul.le.trans (hb j)) hf
    (show n*L ∈ Set.Icc (f n) (f u) from ⟨h2,h1⟩)
  have o : Oracle x a L := ⟨hn,hu.trans_le hpa.1,hL,hx,ht,by
    change f a / n = L
    rw [he,mul_div_cancel_left₀ _ hn.ne']⟩
  have uniq {a b : ℝ} (oa : Oracle x a L) (ob : Oracle x b L) (hab : a < b) : False := by
    have hfa : f a = L*n := (div_eq_iff hn.ne').mp oa.rate
    have hfb : f b = L*n := (div_eq_iff hn.ne').mp ob.rate
    obtain ⟨i,hi⟩ : ∃ i, b < x i := by
      by_contra! h
      have hh : f b = 0 := by simp [f,atomRate,h]
      nlinarith
    have hm (k : Fin n) : atomRate b (x k) ≤ atomRate a (x k) := by
      rw [ha ob.pos,ha oa.pos]
      exact Real.log_le_log (by positivity) (max_le_max le_rfl
        (div_le_div_of_nonneg_left (hx k) oa.pos hab.le))
    have hl : atomRate b (x i) < atomRate a (x i) := by
      rw [ha ob.pos,ha oa.pos,max_eq_right ((one_le_div ob.pos).mpr hi.le),
        max_eq_right ((one_le_div oa.pos).mpr (hab.trans hi).le)]
      exact Real.log_lt_log (div_pos (ob.pos.trans hi) ob.pos)
        (div_lt_div_of_pos_left (ob.pos.trans hi) oa.pos hab)
    have hh : f b < f a := Finset.sum_lt_sum (fun k _ => hm k) ⟨i,Finset.mem_univ i,hl⟩
    linarith
  refine ⟨a,o,?_⟩
  intro b ob
  exact le_antisymm (le_of_not_gt (uniq o ob)) (le_of_not_gt (uniq ob o))

open WithLp

def nearest (a : Fin n → ℝ) (U : Rotation n) {C : Finset (Space n)} (h : C.Nonempty)
    (w : Fin n → ℝ) := C.inf' h (fun v => loss a w (U v))

theorem nearest_cont (a : Fin n → ℝ) (U : Rotation n) {C : Finset (Space n)} (h : C.Nonempty) :
    Continuous (nearest a U h) :=
  Continuous.finset_inf'_apply (f:=fun v w => loss a w (U v)) h (fun _ _ =>
    by unfold loss; fun_prop)

theorem nearest_integrable (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (U : Rotation n) {C : Finset (Space n)} (h : C.Nonempty) :
    Integrable (nearest a U h) (law n) := by
  obtain ⟨v,hv⟩ := h
  let g (i : Fin n) (w : Fin n → ℝ) := a i*(2*(w i)^2+2*(U v i)^2)
  have hi (i : Fin n) : Integrable (g i) (law n) :=
    (((Integrable.of_integral_ne_zero ((second i).trans_ne one_ne_zero)).const_mul 2).add
      (integrable_const (2*(U v i)^2))).const_mul _
  apply Integrable.mono' (integrable_finsetSum Finset.univ (fun i _ => hi i))
    (nearest_cont _ _ _).aestronglyMeasurable
  filter_upwards with w
  have hn : 0 ≤ nearest a U ⟨v,hv⟩ w :=
    Finset.le_inf' _ _ (fun u _ => Finset.sum_nonneg (fun i _ =>
      mul_nonneg (ha i) (sq_nonneg _)))
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  apply le_trans (Finset.inf'_le (fun z => loss a w (U z)) hv)
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (w i+U v i)]) (ha i))

/-- Compare directly with the expected minimum in the source coordinates.
For a metric Uᵀ diag(a) U, the summands are aᵢ (U(w-v))ᵢ². -/
theorem achieves_iff (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hn : 0 < (n:ℝ))
    (U : Rotation n) {C : Finset (Space n)} (h : C.Nonempty) (D : ℝ) :
    Achieves a U C D ↔
      (∫ w : Space n, C.inf' h (fun v => ∑ i, a i*(U (w-v) i)^2)
        ∂stdGaussian (Space n))/n ≤ D := by
  have hg : (law n).map (toLp 2) = stdGaussian (Space n) := map_pi_eq_stdGaussian
  let f (w : Space n) := nearest a U h (ofLp w)
  have hf : Continuous f := (nearest_cont _ _ _).comp (by fun_prop)
  have hi : (∫ w : Space n, C.inf' h (fun v => ∑ i, a i*(U (w-v) i)^2)
        ∂stdGaussian (Space n)) = ∫ w, nearest a U h w ∂law n := by
    have he : (fun w : Space n => C.inf' h (fun v => ∑ i, a i*(U (w-v) i)^2)) =
        fun w => f (U w) := by
      funext w
      simp only [map_sub,PiLp.sub_apply,f,nearest,loss]
    rw [he,← integral_map U.continuous.aemeasurable hf.aestronglyMeasurable,
      stdGaussian_map,← hg,integral_map (by fun_prop) hf.aestronglyMeasurable]
  rw [hi,div_le_iff₀ hn,mul_comm D]
  have hh := nearest_integrable a ha U h
  constructor
  · rintro ⟨g,hg,hv,he⟩
    apply le_trans _ he
    apply integral_mono hh hg
    intro w
    obtain ⟨u,hu,hle⟩ := hv w
    exact (Finset.inf'_le (fun z => loss a w (U z)) hu).trans hle
  · intro hle
    refine ⟨_,hh,?_,hle⟩
    intro w
    obtain ⟨v,hv,hmin⟩ := Finset.exists_mem_eq_inf' h (fun v => loss a w (U v))
    exact ⟨v,hv,hmin.ge⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Correspondence -/

open Filter Topology Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization
variable {r m a t x : ℝ}

def g₁ (a : ℝ) := K (1/a)
def lagrangian (a m t y : ℝ) := Real.log (1+y)+a*slack t y-m*atomRate t y

theorem g₁_max (ha : 0 < a) :
    IsGreatest {z | ∃ y : ℝ, 0 < y ∧ z = Real.log (1+y)-a*(y^2/(1+y))} (g₁ a) := by
  have he : 0 < 1/a := by positivity
  constructor
  · refine ⟨lower (1/a)-1,sub_pos.mpr (lower_gt he),?_⟩
    rw [g₁,K,show 1+(lower (1/a)-1) = lower (1/a) by ring,one_div,div_inv_eq_mul]
    ring
  rintro z ⟨y,hy,rfl⟩
  have hh := inactive_bound he.le hy.le
  apply le_of_mul_le_mul_left _ he
  rw [g₁,mul_sub,← mul_assoc,one_div_mul_cancel ha.ne',one_mul]
  rw [show y/(1+y)-y = -(y^2/(1+y)) by field_simp; ring] at hh
  linarith

theorem g₁_prime (ha : 0 < a) : HasDerivAt g₁ (-cost (1/a)) a := by
  have he : 0 < 1/a := by positivity
  have hp : IsLocalMin (fun z => g₁ z + z*cost (1/a)) a := by
    filter_upwards [lt_mem_nhds ha] with z hz
    have hh := (g₁_max hz).2 (show Real.log (lower (1/a))-z*cost (1/a) ∈ _ from
      ⟨lower (1/a)-1,sub_pos.mpr (lower_gt he),by
        rw [show 1+(lower (1/a)-1) = lower (1/a) by ring]; rfl⟩)
    change g₁ a + a*cost (1/a) ≤ g₁ z + z*cost (1/a)
    rw [show g₁ a = Real.log (lower (1/a))-a*cost (1/a) by
      rw [g₁,K,cost,one_div,div_inv_eq_mul]; ring]
    linarith
  have hd : AnalyticAt ℝ g₁ a := (K_analytic _).comp_of_eq
    ((analyticAt_const (v:=(1:ℝ))).div analyticAt_id ha.ne') rfl
  have hh := hd.differentiableAt.hasDerivAt
  have hk := hp.hasDerivAt_eq_zero (hh.add ((hasDerivAt_id' a).mul_const (cost (1/a))))
  convert hh using 1
  linarith

theorem g₁_second (hm : 1 < m) :
    HasDerivAt (deriv g₁) (lowCurvature m) (alpha m) ∧ 0 < lowCurvature m := by
  have he := (admissible hm).epsilon
  have ha : 0 < alpha m := by unfold alpha; positivity
  refine ⟨?_,by unfold lowCurvature; positivity⟩
  have hg : deriv g₁ =ᶠ[𝓝 (alpha m)] fun z => -cost (1/z) := by
    filter_upwards [lt_mem_nhds ha] with z hz using (g₁_prime hz).deriv
  have hp := (hasDerivAt_const (alpha m) (1:ℝ)).div (hasDerivAt_id' (alpha m)) ha.ne'
  apply HasDerivAt.congr_of_eventuallyEq _ hg
  convert ((cost_prime _).comp (alpha m) hp).neg using 1 <;> try rfl
  simp only [alpha,lowCurvature,Pi.div_apply,one_div,inv_inv]
  field_simp; ring

theorem lagrangian_prime (ht : 0 < t) (hx : t < x) (a m : ℝ) :
    HasDerivAt (lagrangian a m t) (1/(1+x)+a/(1+x)^2-m/x) x := by
  have h := ht.trans hx
  have hu : 1+x ≠ 0 := by positivity
  have hh : lagrangian a m t =ᶠ[𝓝 x] fun y =>
      Real.log (1+y)+a*(y/(1+y)-t)-m*Real.log (y/t) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [lagrangian,slack,atomRate,hy.not_ge,min_eq_right hy.le]
  have hd := hasDerivAt_id' x
  apply HasDerivAt.congr_of_eventuallyEq _ hh
  convert (((hd.const_add 1).log hu).add (((hd.div (hd.const_add 1) hu).sub_const t).const_mul a)).sub
    (((hd.div_const t).log (div_pos h ht).ne').const_mul m) using 1
  field_simp
  ring

theorem lagrangian_second (hm : 1 < m) :
    HasDerivAt (deriv (lagrangian (alpha m) m (level m))) (-highCurvature m) (high m) := by
  have ht := level_pos hm
  have hx := (admissible hm).upper
  have hh : level m < high m := by
    rw [level_eq hm]
    have ha := (admissible hm).mass
    unfold excess at ha
    exact (sub_pos.mp ha).trans (div_lt_self hx (by linarith))
  have he : deriv (lagrangian (alpha m) m (level m)) =ᶠ[𝓝 (high m)]
      fun y => 1/(1+y)+alpha m/(1+y)^2-m/y := by
    filter_upwards [lt_mem_nhds hh] with y hy using (lagrangian_prime ht hy _ _).deriv
  have hd := hasDerivAt_id' (high m)
  have hp : 1+high m ≠ 0 := by positivity
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (((hasDerivAt_const (high m) (1:ℝ)).div (hd.const_add 1) hp).add
    ((hasDerivAt_const (high m) (alpha m)).div ((hd.const_add 1).pow 2)
      (pow_ne_zero 2 hp))).sub ((hasDerivAt_const (high m) m).div hd hx.ne') using 1
  simp only [Pi.pow_apply]
  unfold highCurvature
  have hh' := stationary hm
  field_simp at hh' ⊢
  linear_combination -hh' * (1+high m)^2

theorem dual_second (hm : 1 < m) :
    HasDerivAt (deriv dual) (curvature m) m := by
  have hh : deriv dual =ᶠ[𝓝 m] fun z => -budget z := by
    filter_upwards [lt_mem_nhds hm] with z hz using (dual_prime hz).deriv
  exact ((by simpa using! (budget_prime hm).neg :
    HasDerivAt (fun z => -budget z) (curvature m) m)).congr_of_eventuallyEq hh

theorem identities (hm : 1 < m) :
    let y := lower (parameter m)-1
    alpha m = m/level m ∧ alpha m = (1+y)/(y*(2+y)) ∧
      level m = high m/(1+high m)^2+1/alpha m*high m/(1+high m) ∧
      0 < y ∧ y < level m ∧ level m < level m/(1-level m) ∧
      level m/(1-level m) < high m := by
  have hh := admissible hm
  have he := hh.epsilon
  have hx := hh.upper
  have hl := lower_gt he
  have h0 := level_pos hm
  have hm' : 0 < m := by linarith
  have ht := hh.lt_one
  have hp := sub_pos.mpr ht
  have hu : (lower (parameter m)-parameter m)*lower (parameter m) = 1 := by
    rw [show lower (parameter m)-parameter m = lower (-parameter m) by
      unfold lower; rw [neg_sq]; ring,lower_mul]
  refine ⟨by unfold level alpha; field_simp,?_,?_,sub_pos.mpr hl,?_,?_,?_⟩
  · rw [alpha,div_eq_div_iff he.ne' (by have := sub_pos.mpr hl; positivity)]
    linarith
  · rw [level_eq hm,threshold,alpha,one_div_one_div]
  · rw [level_eq hm]; exact hh.below
  · rw [level_eq hm,lt_div_iff₀ hp]; nlinarith [hh.larger]
  · rw [level_eq hm,div_lt_iff₀ hp]
    have ha := (lt_div_iff₀ (by positivity)).mp (sub_pos.mp hh.mass)
    linarith

def optimalMultiplier (r : ℝ) := mu (scale*r)
theorem optimizer_analytic (hr : 0 < r) :
    AnalyticAt ℝ optimalMultiplier r ∧
    AnalyticAt ℝ (fun z => lower (parameter (optimalMultiplier z))-1) r ∧
    AnalyticAt ℝ (fun z => level (optimalMultiplier z)) r ∧
    AnalyticAt ℝ (fun z => high (optimalMultiplier z)) r ∧
    AnalyticAt ℝ (fun z => alpha (optimalMultiplier z)) r := by
  have hL := mul_pos scale_pos hr
  have hm : 1 < optimalMultiplier r := (mu_spec hL).1
  have hp : AnalyticAt ℝ optimalMultiplier r := (mu_analytic hL).comp_of_eq
    ((analyticAt_const (v:=scale)).mul analyticAt_id) rfl
  have he : AnalyticAt ℝ (fun z => parameter (optimalMultiplier z)) r :=
    (parameter_analytic hm).comp_of_eq hp rfl
  exact ⟨hp,((lower_analytic _).comp_of_eq he rfl).sub analyticAt_const,hp.mul he,
    (high_analytic hm).comp_of_eq hp rfl,analyticAt_const.div he (admissible hm).epsilon.ne'⟩


theorem pair_mem {L a s b : ℝ} (h : Feasible L a s b) : pairValue a s b ∈ values L := by
  let w := pairWeight a s b
  have ha := h.low
  have hs := ha.trans_le h.le
  have h₁ := sub_pos.mpr h.lt
  have hsb : s < b := (show s < s/(1-s) by rw [lt_div_iff₀ h₁]; nlinarith).trans h.large
  have hb := hs.trans hsb
  have hhigh : 0 < b/(1+b)-s := by
    rw [sub_pos,lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ h₁).mp h.large]
  have hc : 0 < a^2/(1+a) := by positivity
  have hd : 0 < a^2/(1+a)+b/(1+b)-s := by linarith
  have hw : 0 < w := div_pos hc hd
  have hw1 : w < 1 := (div_lt_one hd).2 (by linarith)
  refine ⟨2,s,fun i => if i = 0 then 1-w else w,fun i => if i = 0 then a else b,
    hs,h.lt,?_,?_,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp [hw.le,hw1.le]
  · intro i; fin_cases i <;> simp [ha.le,hb.le]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two,slack,min_eq_left h.le,min_eq_right hsb.le]
    rw [show a/(1+a)-a = -(a^2/(1+a)) by field_simp; ring]
    have hq : w * (a^2/(1+a)+b/(1+b)-s) = a^2/(1+a) := div_mul_cancel₀ _ hd.ne'
    linarith
  · simpa [Fin.sum_univ_two,atomRate,h.le,hsb.not_ge,w] using h.full
  · simp [Fin.sum_univ_two,pairValue,w]
    have hh := h.full
    rw [Real.log_div hb.ne' hs.ne'] at hh
    rw [Real.log_div (by positivity) hb.ne',Real.log_mul hs.ne' (by positivity)]
    linarith

theorem two_atom (hr : 0 < r) :
    let L := scale*r
    let m := mu L
    let y := lower (parameter m)-1
    let t := level m
    let b := high m
    Gaussian.zeroPrice r = Gaussian.additivePrice r ∧
    Gaussian.additivePrice r = price r ∧
    IsGreatest {z | ∃ s ∈ Ioo (0:ℝ) 1, z = fixed s L/scale} (price r) ∧
    IsGreatest {z | ∃ a s x, Feasible L a s x ∧ z = pairValue a s x/scale} (price r) ∧
    Feasible L y t b ∧ pairValue y t b/scale = price r ∧
    0 < y ∧ y < t ∧ t < t/(1-t) ∧ t/(1-t) < b ∧
    ∀ a s x, Feasible L a s x → pairValue a s x/scale = price r → a=y ∧ s=t ∧ x=b := by
  obtain ⟨hz,ha,_⟩ := Gaussian.operational hr
  have hL := mul_pos scale_pos hr
  have hm := (mu_spec hL).1
  obtain ⟨hf,hv⟩ := pair_canonical hL
  obtain ⟨_,_,_,hl,hlt,ht,htb⟩ := identities hm
  refine ⟨hz.trans ha.symm,ha,?_,?_,hf,congrArg (·/scale) hv,hl,hlt,ht,htb,?_⟩
  · obtain ⟨t,ht,he,hb⟩ := fixed_attains hL
    exact ⟨⟨t,ht,congrArg (·/scale) he.symm⟩,by
      rintro _ ⟨s,hs,rfl⟩
      exact div_le_div_of_nonneg_right ((hb s hs).trans_eq he) scale_pos.le⟩
  · refine ⟨⟨_,_,_,hf,congrArg (·/scale) hv.symm⟩,?_⟩
    rintro _ ⟨a,s,x,h,rfl⟩
    obtain ⟨_,_,_,_,_,hv⟩ := all_rates hL
    exact div_le_div_of_nonneg_right ((hv.2 (pair_mem h)).trans hv.csSup_eq.ge) scale_pos.le
  · intro a s x h he
    exact pair_unique hL h ((div_left_inj₀ scale_pos.ne').mp he)

theorem ceiling_formula {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) (h : phi y = 0) :
    let t := y*(2+y)/(1+y)
    let v := (Real.log (1+y)-y/(2+y))/scale
    IsLUB (price '' Ioi 0) v ∧ Tendsto price atTop (𝓝 v) ∧
    Limit.c y/Limit.D y t = y^2/(1-y) := by
  obtain ⟨he,_,hk⟩ := endpoint_of_phi hy h
  have hh := price_cap he
  rw [hk] at hh
  refine ⟨hh.1,hh.2,?_⟩
  have hp := hy.1
  have hu := sub_pos.mpr hy.2
  rw [(Limit.center hy h rfl).2.2.1,Limit.c]
  field_simp

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization
