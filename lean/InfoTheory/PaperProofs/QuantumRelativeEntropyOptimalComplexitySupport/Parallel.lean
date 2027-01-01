import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Product

/-! Product readout for all entropy query trials in Theorem 2(b). -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Parallel
open Recovery Batch Product
variable {I : Type} [Fintype I] [DecidableEq I] {H : I → Type} [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (H i)] {Y : I → Type} [∀ i, Fintype (Y i)]

lemma born_real {V : Type} [Fintype V] [DecidableEq V] (e : V) {M : Op V}
    (hm : M.PosSemidef) (U : Op V) :
    (Born e M U:ℂ)=(star U*M*U) e e := by
  exact Complex.conj_eq_iff_re.mp ((hm.conjTranspose_mul_mul_same U).isHermitian.apply e e)

lemma independent (e : ∀ i, H i) (M : ∀ i, Y i → Op (H i)) (U : ∀ i, Op (H i))
    (hm : ∀ i y, (M i y).PosSemidef) (y : ∀ i, Y i) :
    Born e (measure M y) (tensor U) = ∏ i, Born (e i) (M i (y i)) (U i) := by
  unfold Born
  rw [star_eq_conjTranspose,tensor_adjoint,Product.measure,tensor_mul,tensor_mul,tensor,of_apply]
  have h (i) := born_real (e i) (hm i (y i)) (U i)
  symm
  rw [← Complex.ofReal_re (∏ i, ((star (U i)*M i (y i)*U i) (e i) (e i)).re),Complex.ofReal_prod]
  simp_rw [← star_eq_conjTranspose]
  exact congrArg Complex.re (prod_congr rfl fun i _ => h i)

variable {d r n k : ℕ} {E : Type} [Fintype E] [DecidableEq E] {j : Fin d × E}
  {price : ℝ → ℝ} {κ L ε : ℝ}

abbrev Gates (d : ℕ) (E : Type) := Bool → Op (Fin d × E)
abbrev JointReg (k : ℕ) (l : Index n → ℕ) := ∀ i, Fin (2*k+1) → Fin (l i)

def many (k : ℕ) (l : Index n → ℕ) (U : ∀ i, Op (Fin (l i))) : Op (JointReg k l) :=
  tensor (fun i => tensor (fun _ : Fin (2*k+1) => U i))

/-- Parallel independent circuits over disjoint registers, each repeated
2k+1 times. Each circuit uses both raw unknown gates and all calls count.
The joint effect and initialization are independent of both gates. -/
def MeetsQueries (d : ℕ) (E : Type) [Fintype E] [DecidableEq E] (j : Fin d × E)
    (r n k budget : ℕ) (κ ε : ℝ) : Prop :=
  ∃ (l cost : Index n → ℕ) (e : JointReg k l)
    (f : ∀ i, Gates d E → Op (Fin (l i))) (Y : Type) (fy : Fintype Y)
    (M : Y → Op (JointReg k l)) (read : Y → ℝ),
    budget = (2*k+1)*∑ i, cost i ∧
    (∀ i, Circuit Bool (Fin d × E) (cost i) (f i)) ∧
    (∀ y, (M y).PosSemidef) ∧ ∑ y, M y = 1 ∧
    ∀ u v : Oracle d E j, u.state.mat ≤ (κ:ℂ) • v.state.mat → v.state.mat.rank ≤ r →
      3/4 ≤ ∑ y, if |read y - entropyD u.state v.state| ≤ ε then
        Born e (M y) (many k l (fun i => f i (inputs u v))) else 0

theorem on_queries (s : Source (.queries (Bool × E) (j.1,false,j.2) : Access d) r price)
    (hk : 1 < κ) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = Lobatto.order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1)) :
    MeetsQueries d E j r n (boost n) (2*amount (boost n) (jobs n L ε s)) κ ε := by
  have hm : ε < min (κ-1) 1 :=
    lt_min (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hk)]) he'
  have hn' : 0 < n := by rw [hn]; exact (Lobatto.order_bounds he hm).1
  have hl' : 1 ≤ L := hl ▸ le_max_left _ _
  let k := boost n
  let a := jobs n L ε s
  have h (i : Index n) := compiled_trial s
    (admissible hn' hl' he he' i).2 (admissible hn' hl' he he' i).1
  choose l e M f hM hf hprob using h
  let B := fun i => measure (Y:=fun _ : Fin (2*k+1) => Fin (a i).size)
    (H:=fun _ => Fin (l i)) (fun _ => M i)
  have hb (i) (y) : (B i y).PosSemidef := tensor_pos (fun j => (hM i).1 (y j))
  let read := fun y : Data k a => readout L (fun i => med (a i) (y i))
  refine ⟨l,fun i => 2*(a i).cost,fun i _ => e i,f,Data k a,inferInstance,
    measure B,read,?_,hf,fun y => tensor_pos (fun i => hb i (y i)),?_,?_⟩
  · rw [← Finset.mul_sum,amount]
    unfold a
    ring
  · apply measure_complete
    intro i
    exact measure_complete _ (fun _ => (hM i).2)
  intro u v hu hv
  have ht (y : Data k a) :
      Born (fun i _ => e i) (measure B y) (many k l (fun i => f i (inputs u v))) =
        joint a (pathOracles u v hn' hl' he he') y := by
    rw [many,independent _ _ _ hb]
    refine prod_congr rfl fun i _ => ?_
    unfold B
    refine Eq.trans (independent (H:=fun _ : Fin (2*k+1) => Fin (l i))
      (Y:=fun _ => Fin (a i).size) (fun _ => e i) (fun _ => M i)
      (fun _ => f i (inputs u v)) (fun _ => (hM i).1) (y i)) ?_
    exact prod_congr rfl fun t _ => (hprob i u v (y i t)).symm
  refine (query_success u v s hk hu hv he he' he'' hn hl hn' hl').trans_eq ?_
  refine sum_congr rfl fun y _ => ?_
  exact if_congr Iff.rfl (ht y).symm rfl

/-- Closed cost bound after all endpoint calls and median repetitions.
The only operational input is a finite entropy POVM in the rank dimension. -/
theorem sample_bound (d : ℕ) (hr : 0 < r) {C R t : ℝ} (hc : 0 ≤ C)
    (hR : 0 ≤ R) (ht : 0 < t)
    (s : Source (.copies : Access r) r (fun q => C*Lobatto.samplePrice R t q))
    (hk : 1 < κ) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = Lobatto.order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1)) :
    ∃ b, Meets d r b κ ε ∧ (b:ℝ) ≤
      3840*C*(log n+3)^3*Lobatto.samplePrice R t (L*(n:ℝ)^2/ε) := by
  obtain ⟨b,hb,hcost⟩ := on_copies d hr s hk he he' he'' hn hl
  have hm : ε < min (κ-1) 1 :=
    lt_min (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hk)]) he'
  have hn' : 0 < n := by rw [hn]; exact (Lobatto.order_bounds he hm).1
  have hl' : 1 ≤ L := hl ▸ le_max_left _ _
  refine ⟨b,hb,hcost.trans ?_⟩
  have hp : 0 ≤ Lobatto.samplePrice R t (L*(n:ℝ)^2/ε) := by
    have h := zero_lt_one.trans_le hl'
    unfold Lobatto.samplePrice
    positivity
  have hlog := Lobatto.log_pad hn'
  have hh : Lobatto.bill n L ε (fun q => C*Lobatto.samplePrice R t q) =
      C*Lobatto.bill n L ε (Lobatto.samplePrice R t) := by
    simp only [Lobatto.bill,← mul_sum]
    ring
  rw [hh]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Lobatto.copy_bill hn' hl' he he' hR ht) hc) (by positivity : 0 ≤ 2*(boost n:ℝ)+1)).trans
  apply (mul_le_mul_of_nonneg_right (boost_bound hn') (by positivity)).trans_eq
  ring

theorem query_bound (s : Source (.queries (Bool × E) (j.1,false,j.2) : Access d) r price)
    {R : ℝ} (hr : 0 ≤ R) (hp : ∀ q, 1 < q → q ≤ cap n L ε → price q ≤ R*q)
    (hk : 1 < κ) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = Lobatto.order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1)) :
    ∃ b, MeetsQueries d E j r n (boost n) b κ ε ∧
      (b:ℝ) ≤ 960*(log n+3)^3*R*(L*(n:ℝ)^2/ε) := by
  have hm : ε < min (κ-1) 1 :=
    lt_min (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hk)]) he'
  have hn' : 0 < n := by rw [hn]; exact (Lobatto.order_bounds he hm).1
  have hl' : 1 ≤ L := hl ▸ le_max_left _ _
  refine ⟨_,on_queries s hk he he' he'' hn hl,?_⟩
  push_cast
  exact queries s hp hn' hl' he he' hr

/-- Chen–Gao–Wang, Theorem 1.1 at inverse tolerance x. -/
def copyRate (r : ℕ) (x : ℝ) :=
  (r:ℝ)^2*x^2 / (log r ^ 2 * (x + log r ^ 2)) + log r ^ 2*x^2

lemma copy_majorant (hr : 2 ≤ r) {x : ℝ} (hx : 1 < x) :
    copyRate r x ≤ Lobatto.samplePrice ((r:ℝ)^2) (log r^2) x := by
  have hl := log_pos (show 1 < (r:ℝ) by exact_mod_cast (show 1 < r by omega))
  have hp : 0 < x := zero_lt_one.trans hx
  unfold copyRate Lobatto.samplePrice
  apply add_le_add_left
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (by positivity) (lt_max_of_lt_left hp))
    (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_left hp.le)) (sq_nonneg _))

lemma copy_identity {x t : ℝ} (hx : 0 < x) (R : ℝ) :
    Lobatto.samplePrice R t x = R*x / (t * max 1 (t/x)) + t*x^2 := by
  have h : max x t = x * max 1 (t/x) := by
    rw [mul_max_of_nonneg _ _ hx.le,mul_one,mul_div_cancel₀ _ hx.ne']
  unfold Lobatto.samplePrice
  rw [h,show R*x^2 = R*x*x by ring,show t*(x * max 1 (t/x)) = t*max 1 (t/x)*x by ring,
    mul_div_mul_right _ _ hx.ne']

/-- Explicit rank dependence. The entropy POVM lives in rank dimension,
with one absolute price coefficient C across r and all tolerances. -/
theorem rank_samples {C : ℝ} (hc : 0 ≤ C)
    (source : ∀ m : ℕ, 2 ≤ m → Source (.copies : Access m) m (fun q => C*copyRate m q))
    (d : ℕ) (hr : 2 ≤ r)
    (hk : 1 < κ) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = Lobatto.order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1)) :
    let A := L*(n:ℝ)^2/ε
    let t := log r^2
    ∃ b, Meets d r b κ ε ∧ (b:ℝ) ≤
      3840*C*(log n+3)^3*((r:ℝ)^2*A/(t * max 1 (t/A)) + t*A^2) := by
  intro A t
  let a := source r hr
  let s : Source (.copies : Access r) r
      (fun q => C*Lobatto.samplePrice ((r:ℝ)^2) (log r^2) q) :=
    ⟨a.call, a.physical, fun q hq =>
      ⟨(a.works q hq).1.trans (mul_le_mul_of_nonneg_left (copy_majorant hr hq) hc),
        (a.works q hq).2⟩⟩
  have hlog := log_pos (show 1 < (r:ℝ) by exact_mod_cast (show 1 < r by omega))
  have hm : ε < min (κ-1) 1 :=
    lt_min (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hk)]) he'
  have hn' : 0 < n := by rw [hn]; exact (Lobatto.order_bounds he hm).1
  have hl' : 0 < L := hl ▸ zero_lt_one.trans_le (le_max_left _ _)
  have ha : 0 < A := by unfold A; positivity
  rw [← copy_identity ha]
  exact sample_bound d (by omega) hc (by positivity) (by positivity) s hk he he' he'' hn hl

/-- A polynomial in log(rq) absorbs the logarithms in Huang et al.,
Theorem 4.2, at a fixed failure probability below 1/3. -/
def queryRate (C : ℝ) (p r : ℕ) (q : ℝ) :=
  C*r*(1+log (r*q))^p*q

theorem rank_queries {C : ℝ} (hc : 0 ≤ C) (p : ℕ)
    (source : ∀ (m d : ℕ) (_ : 2 ≤ m) (F : Type) [Fintype F] [DecidableEq F]
      (i : Fin d × F), Source (.queries F i : Access d) m (queryRate C p m))
    (hr : 2 ≤ r) (hk : 1 < κ) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = Lobatto.order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1)) :
    ∃ b, MeetsQueries d E j r n (boost n) b κ ε ∧
      (b:ℝ) ≤ 960*(log n+3)^3*(C*r*(1+log (r*max 1 (cap n L ε)))^p)*(L*(n:ℝ)^2/ε) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hpos : 0 < (r:ℝ) := zero_lt_one.trans_le hr'
  have hl' := log_nonneg (one_le_mul_of_one_le_of_one_le hr' (le_max_left 1 (cap n L ε)))
  refine query_bound (source r d hr (Bool × E) (j.1,false,j.2)) (by positivity) ?_
    hk he he' he'' hn hl
  intro q hq hu
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le hr' hq.le)
  unfold queryRate
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hq.le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (log_le_log (mul_pos hpos (zero_lt_one.trans hq))
      (mul_le_mul_of_nonneg_left (le_max_of_le_right hu) hpos.le))) _

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Parallel
