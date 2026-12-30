import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.SwitchModes

/-! # Exact separation for arbitrary sender counts

The copied switches are classical conditioning variables. Each sender has
a law on entire switch strings. The data densities can depend on the
sender's own string, with arbitrary entanglement between slots.
-/
noncomputable section
open Matrix Finset Set
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {m n : ℕ}

abbrev Strings (m n : ℕ) := Fin m → Fin n → Bit
abbrev Laws (m n : ℕ) := Fin m → ProbDist (Fin n → Bit)

def independent (p : Laws m n) : ProbDist (Strings m n) where
  pmf s := ∏ j, (p j).pmf (s j)
  nonneg _ := Finset.prod_nonneg (fun _ _ => (p _).nonneg _)
  sum_one := by rw [← Fintype.prod_sum]; simp [ProbDist.sum_one]

structure Input (m n : ℕ) where
  law : Laws m n
  first : (Fin n → Bit) → Block Bit n
  second : (Fin n → Bit) → Block Bit n

def modes (s : Strings m n) (t : Fin n) := mode (fun j => s j t)

def conditional (a b : Fin m) (x : Input m n) (s : Strings m n) :=
  matrixTriple (Family.joint (fun i => branch (modes s i)))
    (x.first (s a)).val (x.second (s b)).val

def triple (a b : Fin m) (x : Input m n) : RateTriple :=
  ∑ s, (independent x.law).pmf s • conditional a b x s

def top (p : Laws m n) : RateTriple := ∑ s, (independent p).pmf s • ∑ i, ideal (modes s i)

def setOfTriples (a b : Fin m) (n : ℕ) : Set RateTriple :=
  {τ | ∃ x : Input m n, τ = triple a b x}

lemma bound (conc : ConditionalConcavity) (h : Data) (a b : Fin m) (x : Input m n) :
    triple a b x ≤ top x.law :=
  Finset.sum_le_sum fun s _ => smul_le_smul_of_nonneg_left
    (mode_optimal conc h (modes s) _ _ (x.first (s a)).property (x.second (s b)).property)
    ((independent x.law).nonneg s)

lemma attainable (h : Data) (a b : Fin m) (p : Laws m n) :
    top p ∈ setOfTriples a b n := by
  let ρ : Block Bit n := ⟨_,tensor_density (fun _ => qubit) (fun _ => h.left.state)⟩
  refine ⟨⟨p,fun _ => ρ,fun _ => ρ⟩,?_⟩
  exact Finset.sum_congr rfl fun s _ => congrArg ((independent p).pmf s • ·)
    (mode_attained h (modes s)).symm

lemma top_sum_le (p : Laws m n) : (top p).1 + (top p).2.2 ≤ (n:ℝ) := by
  simp only [top,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    ← Finset.sum_add_distrib, ← mul_add]
  calc
    _ ≤ ∑ s, (independent p).pmf s * n := by
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ((independent p).nonneg s)
      calc
        _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun t _ => by
          unfold ideal
          split_ifs <;> norm_num
        _ = _ := by simp
    _ = _ := by rw [← Finset.sum_mul,(independent p).sum_one,one_mul]

def chance (p : Laws m 1) (j : Fin m) := (p j).pmf (fun _ => 0)

lemma chance_other (p : Laws m 1) (j : Fin m) : (p j).pmf (fun _ => 1) = 1 - chance p j := by
  have hs := (p j).sum_one
  let e : Bit ≃ (Fin 1 → Bit) :=
    ⟨fun b _ => b,fun f => f 0,fun _ => rfl,fun f => funext fun i => by fin_cases i; rfl⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two] at hs
  change chance p j + (p j).pmf (fun _ => 1) = 1 at hs
  linarith

lemma ideal_once (a : Fin m) (s : Strings m 1) :
    (∑ i, ideal (modes s i)) =
      (if s = (fun _ _ => 0) then ((1,1,0) : RateTriple) else 0) +
      (if s = (fun _ _ => 1) then ((0,1,1) : RateTriple) else 0) := by
  have he (v : Bit) : (fun j => s j 0) = (fun _ => v) ↔ s = (fun _ _ => v) := by
    refine ⟨fun h => funext fun j => funext fun i => ?_,fun h => by rw [h]⟩
    fin_cases i
    exact congrFun h j
  rw [Fin.sum_univ_one]
  simp only [modes,mode,he]
  by_cases hh : s = (fun _ _ => 0)
  · have hn : s ≠ (fun _ _ => 1) := fun h => by
      have ht := congrFun (congrFun (hh.symm.trans h) a) 0
      exact absurd ht (by decide : (0:Bit) ≠ 1)
    rw [ite_eq_left hh,ite_eq_left hh,ite_eq_right hn]
    simp [ideal]
  · split_ifs <;> simp_all [ideal]

def target (u v : ℝ) : RateTriple := (u,u+v,v)

lemma top_once (a : Fin m) (p : Laws m 1) :
    top p = target (∏ j, chance p j) (∏ j, (1 - chance p j)) := by
  simp only [top,ideal_once a, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,independent,chance_other]
  ext <;> simp [target,chance]

def fair (m : ℕ) : Laws m 1 := fun _ => ProbDist.uniform

lemma top_fair (a : Fin m) :
    top (fair m) = target ((2:ℝ)⁻¹ ^ m) ((2:ℝ)⁻¹ ^ m) := by
  rw [top_once a]
  have he (j : Fin m) : chance (fair m) j = (2:ℝ)⁻¹ := by
    simp [chance, fair, ProbDist.uniform, Bit]
  simp [he, show (1:ℝ) - 2⁻¹ = 2⁻¹ by norm_num]

def point (v : Fin n → Bit) : ProbDist (Fin n → Bit) where
  pmf u := if u = v then 1 else 0
  nonneg u := by split <;> norm_num
  sum_one := by simp

lemma top_point (v : Fin n → Bit) :
    top (fun _ : Fin m => point v) = ∑ t : Fin n, ideal (mode (fun _ : Fin m => v t)) := by
  have he (s : Strings m n) :
      (independent (fun _ => point v)).pmf s = if s = (fun _ => v) then 1 else 0 := by
    simp only [independent,point,Fintype.prod_boole,← funext_iff]
  simp [top,he,ite_smul,modes]

lemma deterministic (h : Data) (a b : Fin m) :
    target 1 0 ∈ setOfTriples a b 1 ∧ target 0 1 ∈ setOfTriples a b 1 ∧
      target 1 1 ∈ setOfTriples a b 2 := by
  have hn : (fun _ : Fin m => (1:Bit)) ≠ (fun _ => 0) :=
    fun h => absurd (congrFun h a) (by decide : (1:Bit) ≠ 0)
  have hx (n : ℕ) (v : Fin n → Bit) :
      (∑ t : Fin n, ideal (mode (fun _ : Fin m => v t))) ∈ setOfTriples a b n :=
    top_point v ▸ attainable h a b (fun _ => point v)
  refine ⟨?_,?_,?_⟩
  · simpa [Fin.sum_univ_one, mode,ideal,target] using hx 1 (fun _ => 0)
  · simpa [Fin.sum_univ_one, mode,hn,ideal,target] using hx 1 (fun _ => 1)
  · simpa [Fin.sum_univ_two,mode,hn,ideal,target,Prod.mk_add_mk] using hx 2 id

/-- The switch-only senders leave pure conditional references.
Their membership in a subset does not change its conditional entropy. -/
def cut (a b : Fin m) (τ : RateTriple) (S : Finset (Fin m)) : ℝ :=
  if a ∈ S then (if b ∈ S then τ.2.2 else τ.1)
  else (if b ∈ S then τ.2.1 else 0)

def weak (a b : Fin m) (τ : RateTriple) : Set (Fin m → ℝ) :=
  {Q | (∀ i, 0 ≤ Q i) ∧ ∀ S, ∑ i ∈ S, Q i ≤ cut a b τ S}

def finite (a b : Fin m) (n : ℕ) : Set (Fin m → ℝ) :=
  closure (convexHull ℝ (⋃ τ ∈ setOfTriples a b n, weak a b τ))

def length (a b : Fin m) (n : ℕ) :=
  (fun Q : Fin m → ℝ => fun i => Q i / (n:ℝ)) '' finite a b n

def regularized (a b : Fin m) :=
  closure (⋃ n : ℕ, ⋃ (_ : 0 < n), length a b n)

def timeshared (a b : Fin m) :=
  ⋃ τ ∈ convexHull ℝ (setOfTriples a b 1), weak a b τ

def axis (a : Fin m) (r : ℝ) := fun i => if i = a then r else 0

lemma axis_in (a b : Fin m) (r : ℝ) (hr : 0 ≤ r) :
    axis a r ∈ weak a b (target r r) := by
  refine ⟨fun i => by unfold axis; split <;> simp [hr],fun S => ?_⟩
  simp only [axis,Finset.sum_ite_eq',cut,target]
  split_ifs <;> linarith

lemma weak_le {a b : Fin m} (hab : a ≠ b) {τ : RateTriple} {Q : Fin m → ℝ}
    (h : Q ∈ weak a b τ) : Q a ≤ τ.1 ∧ Q a ≤ τ.2.2 := by
  constructor
  · simpa [cut,hab.symm] using h.2 {a}
  · have hh := h.2 {a,b}
    simp [cut,hab] at hh
    linarith [h.1 b]

lemma finite_in {a b : Fin m} {τ : RateTriple} (ht : τ ∈ setOfTriples a b n) :
    weak a b τ ⊆ finite a b n :=
  fun _ h => subset_closure (subset_convexHull ℝ _ (Set.mem_iUnion₂.mpr ⟨τ,ht,h⟩))

def ceilingSet (a : Fin m) (r : ℝ) := {Q : Fin m → ℝ | Q a ≤ r}

lemma ceiling_closed (a : Fin m) (r : ℝ) : IsClosed (ceilingSet a r) :=
  isClosed_le (continuous_apply a) continuous_const

lemma ceiling_convex (a : Fin m) (r : ℝ) : Convex ℝ (ceilingSet a r) := by
  intro x hx y hy u v hu hv huv
  change u * x a + v * y a ≤ r
  exact (add_le_add (mul_le_mul_of_nonneg_left hx hu)
    (mul_le_mul_of_nonneg_left hy hv)).trans (by rw [← add_mul,huv,one_mul])

lemma finite_upper {a b : Fin m} (hab : a ≠ b) (r : ℝ)
    (h : ∀ τ ∈ setOfTriples a b n, min τ.1 τ.2.2 ≤ r) :
    finite a b n ⊆ ceilingSet a r := by
  refine closure_minimal (convexHull_min (Set.iUnion₂_subset fun τ ht =>
    fun Q hQ => ?_) (ceiling_convex a r)) (ceiling_closed a r)
  have hh := weak_le hab hQ
  exact (le_min hh.1 hh.2).trans (h τ ht)

def maximum (a : Fin m) (S : Set (Fin m → ℝ)) (r : ℝ) :=
  IsGreatest ((fun Q => Q a) '' S) r

lemma max_of (a : Fin m) (S : Set (Fin m → ℝ)) (r : ℝ)
    (h : axis a r ∈ S) (h' : S ⊆ ceilingSet a r) : maximum a S r := by
  refine ⟨⟨axis a r,h,by simp [axis]⟩,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact h' hQ

lemma one_max (conc : ConditionalConcavity) (h : Data) {a b : Fin m}
    (hm : 2 ≤ m) (hab : a ≠ b) : maximum a (finite a b 1) ((2:ℝ)⁻¹ ^ m) := by
  apply max_of
  · have hh := attainable h a b (fair m)
    rw [top_fair a] at hh
    exact finite_in hh (axis_in a b _ (by positivity))
  apply finite_upper hab
  rintro _ ⟨x,rfl⟩
  have hh := bound conc h a b x
  rw [top_once a] at hh
  refine (min_le_min hh.1 hh.2.2).trans ?_
  refine (proposition1_msender_separation m hm).1 (chance x.law)
    (fun j => (x.law j).nonneg _) (fun j => ?_)
  exact sub_nonneg.mp (by rw [← chance_other]; exact (x.law j).nonneg _)

lemma total_upper (conc : ConditionalConcavity) (h : Data) (a b : Fin m)
    (τ : RateTriple) (ht : τ ∈ setOfTriples a b n) :
    τ.1 + τ.2.2 ≤ (n:ℝ) := by
  obtain ⟨x,rfl⟩ := ht
  have hh := bound conc h a b x
  exact (add_le_add hh.1 hh.2.2).trans (top_sum_le x.law)

lemma length_upper (conc : ConditionalConcavity) (h : Data)
    {a b : Fin m} (hab : a ≠ b) (hn : 0 < n) : length a b n ⊆ ceilingSet a (1/2) := by
  rintro _ ⟨Q,hQ,rfl⟩
  refine (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr (finite_upper hab _ ?_ hQ)
  intro τ ht
  linarith [total_upper conc h a b τ ht, min_le_left τ.1 τ.2.2,min_le_right τ.1 τ.2.2]

lemma two_in (h : Data) (a b : Fin m) : axis a (1/2) ∈ length a b 2 := by
  refine ⟨axis a 1,finite_in (deterministic h a b).2.2 (axis_in a b _ (by norm_num)),?_⟩

  · ext i
    by_cases hi : i = a <;> simp [axis,hi]

lemma time_max (conc : ConditionalConcavity) (h : Data) {a b : Fin m} (hab : a ≠ b) :
    maximum a (timeshared a b) (1/2) := by
  apply max_of
  · refine Set.mem_iUnion₂.mpr ⟨_,?_,axis_in a b _ (by norm_num)⟩
    obtain ⟨hx,hy,_⟩ := deterministic h a b
    have ht := convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have he : (1/2:ℝ) • target 1 0 + (1/2:ℝ) • target 0 1 = target (1/2) (1/2) := by
      ext <;> norm_num [target]
    exact he ▸ ht
  have hs : convexHull ℝ (setOfTriples a b 1) ⊆ {τ : RateTriple | τ.1 + τ.2.2 ≤ 1} := by
    refine convexHull_min (fun τ ht => by simpa using total_upper conc h a b τ ht) ?_
    intro x hx y hy u v hu hv huv
    change x.1 + x.2.2 ≤ 1 at hx
    change y.1 + y.2.2 ≤ 1 at hy
    change u*x.1 + v*y.1 + (u*x.2.2 + v*y.2.2) ≤ 1
    nlinarith
  refine Set.iUnion₂_subset fun τ ht Q hQ => ?_
  have hh := weak_le hab hQ
  have hsum : τ.1 + τ.2.2 ≤ 1 := hs ht
  change Q a ≤ 1/2
  linarith

theorem separation (conc : ConditionalConcavity) (h : Data) {a b : Fin m}
    (hm : 2 ≤ m) (hab : a ≠ b) :
    maximum a (finite a b 1) ((2:ℝ)⁻¹ ^ m) ∧
    maximum a (length a b 2) (1/2) ∧ maximum a (regularized a b) (1/2) ∧
    maximum a (timeshared a b) (1/2) ∧
    (1/2) / ((2:ℝ)⁻¹ ^ m) = 2 ^ (m - 1) := by
  refine ⟨one_max conc h hm hab, max_of _ _ _ (two_in h a b)
    (length_upper conc h hab (by decide)),?_,time_max conc h hab,
    (proposition1_msender_separation m hm).2.2.2⟩
  exact max_of a _ _ (subset_closure (Set.mem_iUnion₂.mpr ⟨2,by decide,two_in h a b⟩))
    (closure_minimal (Set.iUnion₂_subset fun n hn => length_upper conc h hab hn)
      (ceiling_closed a _))

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi
