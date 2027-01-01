import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Mixture
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Twirl

/-! An explicit finite product experiment for Theorem 2(b). A price is
a bound on one run of a cited entropy primitive for an inverse tolerance.
Only the primitive's single-run guarantees are inputs. -/
noncomputable section
open Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Batch
open Lobatto

variable {d n k r : ℕ} {L ε : ℝ}
abbrev Index (n : ℕ) := Fin (n+1) ⊕ Bool

def atTime (L : ℝ) : Index n → ℝ
  | .inl i => timeNode L n i
  | .inr true => 1
  | .inr false => 0

def demand (L ε : ℝ) : Index n → ℝ
  | .inl i => allocation n L ε i
  | .inr _ => 8/ε

lemma admissible (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1) (i : Index n) :
    atTime L i ∈ Set.Icc (0:ℝ) 1 ∧ 1 < demand L ε i := by
  rcases i with i|b
  · have hp := zero_lt_one.trans_le hl
    have h := time_bounds hp n i
    refine ⟨⟨h.1,h.2.trans ?_⟩,allocation_gt hn (Nat.le_of_lt_succ i.isLt) hl he he'⟩
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hh : 1 < 8/ε := (lt_div_iff₀ he).mpr (by linarith)
    cases b <;> simp [atTime,demand,hh]

/-- The target is the state stored by the input. It need not determine the
law of an individual run. Purified entropy estimators may depend on the
particular unitary extension, controlled calls and workspace. -/
structure Ticket (X : Type) where
  size : ℕ
  cost : ℕ
  read : Fin size → ℝ
  pmf : X → Fin size → ℝ

variable {X : Type}

def Good (τ : X → DensityMatrix d) (r : ℕ) (price : ℝ → ℝ)
    (q : ℝ) (A : Ticket X) : Prop :=
  A.cost ≤ price q ∧ ∀ x : X, (τ x).mat.rank ≤ r →
    (∀ i, 0 ≤ A.pmf x i) ∧ (∑ i, A.pmf x i) = 1 ∧
      ∑ i, (if q⁻¹ < |A.read i-entropy (τ x)| then A.pmf x i else 0) ≤ 1/3

/-- The oracle type tracks the full unitary, including the behavior off
the distinguished input. The phantom field `state` is the true marginal
against which the external entropy routine is specified. -/
structure Oracle (d : ℕ) (E : Type) [Fintype E] [DecidableEq E] (j : Fin d × E) where
  state : DensityMatrix d
  gate : Mixture.Op (Fin d × E)
  unitary_gate : gate ∈ unitary _
  correct : Mixture.represents gate j state

open Recovery (Hist power)
open scoped Kronecker

/-- The only operations that inspect the unknown gates are calls.
Control and adjoints preserve query count. Relabeling a register and
adjoining untouched workspace are free. -/
inductive Circuit (L I : Type) [Fintype I] [DecidableEq I] :
    {H : Type} → [Fintype H] → [DecidableEq H] → ℕ → ((L → Mixture.Op I) → Mixture.Op H) → Prop
  | ask (i : L) : Circuit L I 1 (fun w => w i)
  | fixed {H : Type} [Fintype H] [DecidableEq H] (U : Mixture.Op H) (h : U ∈ unitary _) :
      Circuit L I 0 (fun _ => U)
  | seq {H : Type} [Fintype H] [DecidableEq H] {m n : ℕ}
      {f g : (L → Mixture.Op I) → Mixture.Op H} :
      Circuit L I m f → Circuit L I n g → Circuit L I (m+n) (fun w => f w * g w)
  | adj {H : Type} [Fintype H] [DecidableEq H] {m : ℕ}
      {f : (L → Mixture.Op I) → Mixture.Op H} :
      Circuit L I m f → Circuit L I m (fun w => star (f w))
  | ctrl {H : Type} [Fintype H] [DecidableEq H] {m : ℕ}
      {f : (L → Mixture.Op I) → Mixture.Op H} (b : Bool) :
      Circuit L I m f → Circuit L I m (fun w =>
        if b then Mixture.select (f w) 1 else Mixture.select 1 (f w))
  | space {H : Type} [Fintype H] [DecidableEq H] {m : ℕ}
      {f : (L → Mixture.Op I) → Mixture.Op H} (K : Type) [Fintype K] [DecidableEq K] :
      Circuit L I m f → Circuit L I m (fun w => f w ⊗ₖ (1:Mixture.Op K))
  | relabel {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] {m : ℕ}
      {f : (L → Mixture.Op I) → Mixture.Op H} (e : K ≃ H) :
      Circuit L I m f → Circuit L I m (fun w => (f w).submatrix e e)

lemma substitute {L I H J K : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    [Fintype K] [DecidableEq K] {m : ℕ} {f : (L → Mixture.Op I) → Mixture.Op H}
    (hf : Circuit L I m f) (g : (J → Mixture.Op K) → L → Mixture.Op I)
    (hg : ∀ i, Circuit J K 2 (fun w => g w i)) :
    Circuit J K (2*m) (fun w => f (g w)) := by
  induction hf with
  | ask i => exact hg i
  | fixed U h => exact Circuit.fixed U h
  | seq h h' ih ih' => rw [Nat.mul_add]; exact ih.seq ih'
  | adj h ih => exact ih.adj
  | ctrl b h ih => exact ih.ctrl b
  | space K h ih => exact ih.space K
  | relabel e h ih => exact ih.relabel e

def Born {H : Type} [Fintype H] [DecidableEq H] (e : H) (M U : Mixture.Op H) : ℝ :=
  ((star U*M*U) e e).re

def POVM {H : Type} [Fintype H] [DecidableEq H] {t : ℕ}
    (M : Fin t → Mixture.Op H) := (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1

def Samples (a : Ticket (DensityMatrix d)) : Prop :=
  ∃ M : Fin a.size → Mixture.Op (Hist a.cost (Fin d)), POVM M ∧
    ∀ u i, a.pmf u i = ((M i * power a.cost u.mat).trace).re

def Calls {E : Type} [Fintype E] [DecidableEq E] {j : Fin d × E}
    (a : Ticket (Oracle d E j)) : Prop :=
  ∃ (l : ℕ) (e : Fin l) (M : Fin a.size → Mixture.Op (Fin l))
      (f : (Unit → Mixture.Op (Fin d × E)) → Mixture.Op (Fin l)),
    POVM M ∧ Circuit Unit (Fin d × E) a.cost f ∧
    ∀ u i, a.pmf u i = Born e (M i) (f (fun _ => u.gate))

inductive Access (d : ℕ)
  | copies
  | queries (E : Type) [Fintype E] [DecidableEq E] (j : Fin d × E)

def Access.Input : Access d → Type
  | .copies => DensityMatrix d
  | @Access.queries _ E u v j => @Oracle d E u v j

def Access.state : (u : Access d) → u.Input → DensityMatrix d
  | .copies => id
  | @Access.queries _ E u v j => @Oracle.state d E u v j

def Access.physical : (u : Access d) → Ticket u.Input → Prop
  | .copies => Samples
  | @Access.queries _ E u v j => @Calls d E u v j

structure Source (u : Access d) (r : ℕ) (price : ℝ → ℝ) where
  call : ℝ → Ticket u.Input
  physical : ∀ q, 1 < q → u.physical (call q)
  works : ∀ q, 1 < q → Good u.state r price q (call q)

abbrev Runs (k : ℕ) (a : Ticket X) := Fin (2*k+1) → Fin a.size

def med (a : Ticket X) (y : Runs k a) := median (a.read ∘ y)
def prob (a : Ticket X) (x : X) (y : Runs k a) := ∏ i, a.pmf x (y i)

lemma med_success {τ : X → DensityMatrix d} {price : ℝ → ℝ} {q : ℝ} {a : Ticket X}
    (ha : Good τ r price q a) (x : X) (hx : (τ x).mat.rank ≤ r)
    (hk : 9*log (4*((n:ℝ)+3)) ≤ k) :
    (∀ y : Runs k a, 0 ≤ prob a x y) ∧
    (∑ y : Runs k a, prob a x y) = 1 ∧
    1 - 1/(4*((n:ℝ)+3)) ≤ ∑ y : Runs k a,
      if |med a y - entropy (τ x)| ≤ q⁻¹ then prob a x y else 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := ha.2 x hx
  have hnorm : ∑ y : Runs k a, prob a x y = 1 := by
    unfold prob
    rw [← Fintype.prod_sum]
    simp [h₁]
  refine ⟨fun y => prod_nonneg fun i _ => h₀ _,hnorm,?_⟩
  have h := median_failure (a.pmf x) a.read h₀ h₁ h₂ hk
  have heq (y : Runs k a) :
      (if |med a y - entropy (τ x)| ≤ q⁻¹ then prob a x y else 0) =
        prob a x y - (if q⁻¹ < |med a y - entropy (τ x)| then prob a x y else 0) := by
    split_ifs <;> first | ring1 | linarith
  simp_rw [heq]
  rw [sum_sub_distrib,hnorm]
  exact sub_le_sub_left h 1

abbrev Data (k : ℕ) (a : Index n → Ticket X) := ∀ i, Runs k (a i)
def joint (a : Index n → Ticket X) (x : Index n → X) (y : Data k a) :=
  ∏ i, prob (a i) (x i) (y i)
def node (v : Index n → ℝ) (i : ℕ) := if hi : i < n+1 then v (.inl ⟨i,hi⟩) else 0
def readout (L : ℝ) (v : Index n → ℝ) :=
  v (.inr false) + 4*L*(∑ j ∈ range (n+1), weight n j * node v j) - v (.inr true)

lemma product_success {I : Type} [Fintype I] [DecidableEq I] {Y : I → Type} [∀ i, Fintype (Y i)]
    (p : ∀ i, Y i → ℝ) (hp : ∀ i y, 0 ≤ p i y)
    (ok : ∀ i, Y i → Prop) [∀ i y, Decidable (ok i y)]
    (accept : (∀ i, Y i) → Prop) [∀ y, Decidable (accept y)]
    (h : ∀ y, (∀ i, ok i (y i)) → accept y)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hok : ∀ i, 1-δ ≤ ∑ y, if ok i y then p i y else 0) :
    1-(Fintype.card I:ℝ)*δ ≤ ∑ y : ∀ i, Y i, if accept y then ∏ i, p i (y i) else 0 := by
  calc
    _ ≤ (1-δ)^(Fintype.card I) := by
      have h := one_add_mul_le_pow (show -2 ≤ -δ by linarith) (Fintype.card I)
      simpa [sub_eq_add_neg] using h
    _ = ∏ _ : I, (1-δ) := by simp
    _ ≤ ∏ i, ∑ y, if ok i y then p i y else 0 :=
      prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hd') (fun i _ => hok i)
    _ ≤ _ := by
      rw [Fintype.prod_sum]
      apply sum_le_sum
      intro y _
      by_cases hy : ∀ i, ok i (y i)
      · simp [hy,h y hy]
      push Not at hy
      obtain ⟨i,hi⟩ := hy
      rw [prod_eq_zero (mem_univ i) (by simp [hi])]
      split
      · exact prod_nonneg fun _ _ => hp _ _
      exact le_rfl

def amount (k : ℕ) (a : Index n → Ticket X) := (2*k+1) * ∑ i, (a i).cost

lemma bill_sum (n : ℕ) (L ε : ℝ) (price : ℝ → ℝ) :
    ∑ i : Index n, price (demand L ε i) = bill n L ε price := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [demand,bill,two_mul]
  rw [← Fin.sum_univ_eq_sum_range (fun j => price (allocation n L ε j)) (n+1)]

variable {u : Access d} {price : ℝ → ℝ}

def jobs (n : ℕ) (L ε : ℝ) (s : Source u r price) : Index n → Ticket u.Input :=
  fun i => s.call (demand L ε i)

lemma charged (s : Source u r price) (hn : 0 < n) (hl : 1 ≤ L)
    (he : 0 < ε) (he' : ε < 1) (k : ℕ) :
    (amount k (jobs n L ε s) : ℝ) ≤ (2*(k:ℝ)+1)*bill n L ε price := by
  unfold amount
  push_cast
  rw [← bill_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun i _ => (s.works _ (admissible hn hl he he' i).2).1

theorem experiment (s : Source u r price) (A B : DensityMatrix d)
    {κ : ℝ} (hk : 1 < κ) (h : A.mat ≤ (κ:ℂ) • B.mat)
    (hr : B.mat.rank ≤ r) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1))
    (hk' : 9*log (4*((n:ℝ)+3)) ≤ k)
    (x : Index n → u.Input) (hx : ∀ i, u.state (x i) = path A B (atTime L i)) :
    let a := jobs n L ε s
    (amount k a : ℝ) ≤ (2*(k:ℝ)+1)*bill n L ε price ∧
    (∀ y : Data k a, 0 ≤ joint a x y) ∧
    (∑ y : Data k a, joint a x y) = 1 ∧
    3/4 ≤ ∑ y : Data k a,
      if |readout L (fun i => med (a i) (y i)) - entropyD A B| ≤ ε
        then joint a x y else 0 := by
  intro a
  have hm : ε < min (κ-1) 1 :=
    lt_min (by linarith [log_le_sub_one_of_pos (zero_lt_one.trans hk)]) he'
  have hn' : 0 < n := by rw [hn]; exact (order_bounds he hm).1
  have hl' : 1 ≤ L := hl ▸ le_max_left _ _
  have ht := admissible hn' hl' he he'
  have hv (i : Index n) := med_success (s.works _ (ht i).2) (x i)
    (by rw [hx];exact (Mixture.path_rank A B h (ht i).1).trans hr) hk'
  refine ⟨charged s hn' hl' he he' _,fun y => prod_nonneg fun i _ => (hv i).1 (y i),?_,?_⟩
  · unfold joint
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun i _ => (hv i).2.1
  let δ := 1/(4*((n:ℝ)+3))
  have hδ : δ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hcard : 3/4 = 1-(Fintype.card (Index n):ℝ)*δ := by
    simp [Index,δ]
    field_simp
    ring
  rw [hcard]
  refine product_success (Y:=fun i => Runs k (a i)) (I:=Index n)
    (fun i => prob (a i) (x i)) (fun i => (hv i).1)
    (fun i y => |med (a i) y-entropy (u.state (x i))| ≤ (demand L ε i)⁻¹)
    (fun y => |readout L (fun i => med (a i) (y i))-entropyD A B| ≤ ε)
    ?_ (by unfold δ;positivity) hδ (fun i => (hv i).2.2)
  intro y hy
  unfold readout
  refine weighted_estimator hn' hl' he he' (fun j => entropy (path A B (timeNode L n j))) (node (fun i => med (a i) (y i))) ?_
    (A:=entropy A) (B:=entropy B) ?_ ?_ ?_
  · intro j hj
    have hji : j < n+1 := Nat.lt_succ_of_le hj
    have hh := hy (.inl ⟨j,hji⟩)
    rw [hx] at hh
    rw [node,dif_pos hji]
    exact hh
  · have hh := hy (.inr true)
    rw [hx,atTime,path_one] at hh
    exact hh
  · have hh := hy (.inr false)
    rw [hx,atTime,path_zero] at hh
    exact hh
  · rw [hl,hn]
    exact entropy_rule A B hk h he he' he''

def boost (n : ℕ) := ⌈9*log (4*((n:ℝ)+3))⌉₊
lemma boost_bound (hn : 0 < n) : 2*(boost n:ℝ)+1 ≤ 20*(log n+3) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 0 ≤ log (4*((n:ℝ)+3)) := log_nonneg (by linarith)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 9*log (4*((n:ℝ)+3)) by positivity)
  have h₃ := log_le_log (show 0 < 4*((n:ℝ)+3) by positivity)
    (show 4*((n:ℝ)+3) ≤ 2^4*n by linarith)
  rw [log_mul (x:=2^4) (by norm_num) (by positivity), log_pow] at h₃
  norm_num at h₃
  unfold boost
  linarith [Real.log_two_lt_d9,log_nonneg hn']

theorem copies {R t C : ℝ} (s : Source u r (fun q => C * samplePrice R t q))
    (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1)
    (hr : 0 ≤ R) (ht : 0 < t) (hc : 0 ≤ C) :
    (amount (boost n) (jobs n L ε s):ℝ) ≤
      3840*C*(log n+3)^3*samplePrice R t (L*(n:ℝ)^2/ε) := by
  apply (charged s hn hl he he' _).trans
  have hprice : 0 ≤ samplePrice R t (L*(n:ℝ)^2/ε) := by
    have hl' := zero_lt_one.trans_le hl
    unfold samplePrice
    positivity
  have hlog := log_pad hn
  have hb : bill n L ε (fun q => C * samplePrice R t q) = C*bill n L ε (samplePrice R t) := by
    simp only [bill,← mul_sum]
    ring
  rw [hb]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (copy_bill hn hl he he' hr ht) hc) (by positivity : 0 ≤ 2*(boost n:ℝ)+1)).trans
  apply (mul_le_mul_of_nonneg_right (boost_bound hn) (by positivity)).trans_eq
  ring

def cap (n : ℕ) (L ε : ℝ) := 24*(log n+3)^2*(L*(n:ℝ)^2/ε)

lemma demand_bound (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1)
    (i : Index n) : demand L ε i ≤ cap n L ε := by
  have h := linear_bill hn hl he
  rw [← bill_sum] at h
  refine le_trans ?_ h
  exact single_le_sum (f:=fun j => id (demand L ε j))
    (fun j _ => zero_le_one.trans (admissible hn hl he he' j).2.le) (mem_univ i)

theorem queries {R : ℝ} (s : Source u r price)
    (hp : ∀ q, 1 < q → q ≤ cap n L ε → price q ≤ R*q)
    (hn : 0 < n) (hl : 1 ≤ L) (he : 0 < ε) (he' : ε < 1) (hr : 0 ≤ R) :
    2*(amount (boost n) (jobs n L ε s):ℝ) ≤
      960*(log n+3)^3*R*(L*(n:ℝ)^2/ε) := by
  have hl' := zero_lt_one.trans_le hl
  have hlog := log_pad hn
  have hh := charged s hn hl he he' (boost n)
  have hb : bill n L ε price ≤ bill n L ε (fun q => R*q) := by
    rw [← bill_sum,← bill_sum]
    exact sum_le_sum fun i _ => hp _ (admissible hn hl he he' i).2 (demand_bound hn hl he he' i)
  have hi := (mul_le_mul_of_nonneg_left (hb.trans (query_bill hn hl he hr))
    (by positivity : 0 ≤ 2*(boost n:ℝ)+1)).trans
    (mul_le_mul_of_nonneg_right (boost_bound hn) (by positivity))
  apply (mul_le_mul_of_nonneg_left (hh.trans hi) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

variable {E : Type} [Fintype E] [DecidableEq E] {j : Fin d × E}

def exchange (d : ℕ) (E : Type) : Fin d × (Bool × E) ≃ Bool × (Fin d × E) :=
  ⟨fun p => (p.2.1,p.1,p.2.2),fun p => (p.2.1,p.1,p.2.2),fun _ => rfl,fun _ => rfl⟩

def combine (u v : Oracle d E j) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Oracle d (Bool × E) (j.1,false,j.2) where
  state := path u.state v.state t
  gate := (Mixture.oracle t u.gate v.gate).submatrix (exchange d E) (exchange d E)
  unitary_gate := by
    have h := Mixture.oracle_unitary u.unitary_gate v.unitary_gate ht
    have hs : star ((Mixture.oracle t u.gate v.gate).submatrix (exchange d E) (exchange d E)) =
        (star (Mixture.oracle t u.gate v.gate)).submatrix (exchange d E) (exchange d E) := by
      rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_submatrix,Matrix.star_eq_conjTranspose]
    constructor <;> rw [hs,Matrix.submatrix_mul_equiv] <;>
      simp only [h.1,h.2,Matrix.submatrix_one_equiv]
  correct := Mixture.prepares u.correct v.correct ht

def pathGate (d : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    (t : ℝ) (w : Bool → Mixture.Op (Fin d × E)) (_ : Unit) :=
  (Mixture.oracle t (w true) (w false)).submatrix (exchange d E) (exchange d E)

theorem compile {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {H : Type} [Fintype H] [DecidableEq H]
    {f : (Unit → Mixture.Op (Fin d × Bool × E)) → Mixture.Op H}
    (hf : Circuit Unit (Fin d × Bool × E) k f) :
    Circuit Bool (Fin d × E) (2*k) (fun w => f (pathGate d E t w)) := by
  apply substitute hf
  intro i
  have c : Circuit Bool (Fin d × E) 0 (fun _ => Mixture.coin t) :=
    Circuit.fixed _ (Mixture.coin_unitary ht)
  have u : Circuit Bool (Fin d × E) 1 (fun w => w true) := Circuit.ask _
  have v : Circuit Bool (Fin d × E) 1 (fun w => w false) := Circuit.ask _
  exact (((u.ctrl true).seq (v.ctrl false)).seq (c.space (Fin d × E))).relabel (exchange d E)

def inputs (u v : Oracle d E j) : Bool → Mixture.Op (Fin d × E)
  | true => u.gate
  | false => v.gate

theorem compiled_trial (s : Source (.queries (Bool × E) (j.1,false,j.2) : Access d) r price)
    {q t : ℝ} (hq : 1 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let a := s.call q
    ∃ (l : ℕ) (e : Fin l) (M : Fin a.size → Mixture.Op (Fin l))
        (f : (Bool → Mixture.Op (Fin d × E)) → Mixture.Op (Fin l)),
      POVM M ∧ Circuit Bool (Fin d × E) (2*a.cost) f ∧
      ∀ (u v : Oracle d E j) i, a.pmf (combine u v t ht) i = Born e (M i) (f (inputs u v)) := by
  intro a
  have h : Calls (E:=Bool × E) (j:=(j.1,false,j.2)) a := s.physical q hq
  obtain ⟨l,e,M,f,hM,hf,hread⟩ := h
  exact ⟨l,e,M,_,hM,compile ht hf,fun u v i => hread (combine u v t ht) i⟩

def pairKraus (t : ℝ) (w : Hist k (Bool × Fin d)) :
    Matrix (Hist k (Fin d)) (Hist k (Fin d × Fin d)) ℂ :=
  Matrix.of fun x i => ∏ j, Mixture.choose d t (w j) (x j) (i j)

lemma pair_complete (d k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ w : Hist k (Bool × Fin d), (pairKraus t w)ᴴ * pairKraus t w = 1 := by
  rw [← Recovery.power_one]
  have h := congrArg (power k) (Mixture.choose_iso (d:=d) ht)
  rw [← h]
  ext i j
  simp only [power,pairKraus,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,star_prod,Finset.prod_mul_distrib,Fintype.prod_sum]

lemma pair_state (u v : DensityMatrix d) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ w : Hist k (Bool × Fin d), pairKraus t w * power k (u.mat ⊗ₖ v.mat) * (pairKraus t w)ᴴ =
      power k (path u v t).mat := by
  rw [← Mixture.choose_state u v ht]
  ext i j
  simp only [power,pairKraus,Matrix.of_apply,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,star_prod,Finset.prod_mul_distrib,Fintype.prod_sum]

def lifted {t : ℝ} (d k : ℕ) (M : Mixture.Op (Hist k (Fin d))) :=
  ∑ w : Hist k (Bool × Fin d), (pairKraus t w)ᴴ * M * pairKraus t w

lemma compiled_measurement (s : Source (.copies : Access d) r price)
    {q t : ℝ} (hq : 1 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let a := s.call q
    ∃ M : Fin a.size → Mixture.Op (Hist a.cost (Fin d × Fin d)), POVM M ∧
      ∀ (u v : DensityMatrix d) i,
        a.pmf (path u v t) i = ((M i * power a.cost (u.mat ⊗ₖ v.mat)).trace).re := by
  intro a
  have h : Samples (d:=d) a := s.physical q hq
  obtain ⟨M,⟨hp,hm⟩,he⟩ := h
  refine ⟨fun i => lifted (t:=t) d _ (M i),⟨?_,?_⟩,?_⟩
  · intro i
    apply Matrix.posSemidef_sum
    exact fun w _ => (hp i).conjTranspose_mul_mul_same _
  · unfold lifted
    rw [sum_comm]
    simp_rw [← Matrix.sum_mul,← Matrix.mul_sum,hm,Matrix.mul_one]
    exact pair_complete d _ ht
  intro u v i
  unfold lifted
  rw [he,← pair_state u v _ ht,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  simp only [Matrix.mul_assoc]
  rw [eq_comm,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

def pathOracles (u v : Oracle d E j) (hn : 0 < n) (hl : 1 ≤ L)
    (he : 0 < ε) (he' : ε < 1) :
    Index n → Oracle d (Bool × E) (j.1,false,j.2) :=
  fun i => combine u v (atTime L i) (admissible hn hl he he' i).1

theorem query_success (u v : Oracle d E j) (s : Source
    (.queries (Bool × E) (j.1,false,j.2) : Access d) r price)
    {κ : ℝ} (hk : 1 < κ) (h : u.state.mat ≤ (κ:ℂ) • v.state.mat)
    (hr : v.state.mat.rank ≤ r) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1))
    (hn' : 0 < n) (hl' : 1 ≤ L) :
    let k := boost n
    let a := jobs n L ε s
    let x := pathOracles u v hn' hl' he he'
    3/4 ≤ ∑ y : Data k a,
      if |readout L (fun i => med (a i) (y i)) - entropyD u.state v.state| ≤ ε
        then joint a x y else 0 :=
  (experiment s u.state v.state hk h hr he he' he'' hn hl (Nat.le_ceil _)
    (pathOracles u v hn' hl' he he') (fun _ => rfl)).2.2.2

theorem copy_success (u v : DensityMatrix d) (s : Source (.copies : Access d) r price)
    {κ : ℝ} (hk : 1 < κ) (h : u.mat ≤ (κ:ℂ) • v.mat)
    (hr : v.mat.rank ≤ r) (he : 0 < ε) (he' : ε < 1) (he'' : ε < log κ/2)
    (hn : n = order (min (κ-1) 1) ε) (hl : L = max 1 (κ-1)) :
    let k := boost n
    let a := jobs n L ε s
    let x := fun i : Index n => path u v (atTime L i)
    3/4 ≤ ∑ y : Data k a,
      if |readout L (fun i => med (a i) (y i)) - entropyD u v| ≤ ε
        then joint a x y else 0 :=
  (experiment s u v hk h hr he he' he'' hn hl (Nat.le_ceil _)
    (fun i : Index n => path u v (atTime L i)) (fun _ => rfl)).2.2.2

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Batch
end
