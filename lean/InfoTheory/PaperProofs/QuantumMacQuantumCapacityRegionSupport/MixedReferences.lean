import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixSwitch

/-! # Mixed reference inputs

Finite ensembles of normalized amplitudes describe mixed reference-input
states. Negative conditional entropy is convex on the resulting output
matrices, whereas the pure-state cuts are separately concave on the two
input marginals of a degradable channel.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {A D B E G R S I J : Type}
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]

def vectorize (ψ : Matrix R A ℂ) : Matrix Unit (R × A) ℂ :=
  Matrix.of fun _ x => ψ x.1 x.2

omit [DecidableEq A] [DecidableEq R] in
lemma vector_trace (ψ : Matrix R A ℂ) :
    (reduced (vectorize ψ)).trace = (reduced ψ).trace := by
  rw [reduced_trace ψ]
  simp [reduced, vectorize, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

structure Ensemble (R A : Type) [Fintype R] [Fintype A] where
  idx : Type
  finite : Fintype idx
  law : @ProbDist idx finite
  amp : idx → Matrix R A ℂ
  norm : ∀ i, (reduced (amp i)).trace = 1

attribute [local instance] Ensemble.finite

def Ensemble.state (x : Ensemble R A) := average x.law.pmf (fun i => reduced (vectorize (x.amp i)))

def Ensemble.input (x : Ensemble R A) := average x.law.pmf (fun i => reduced (x.amp i))

omit [DecidableEq A] [DecidableEq R] in
lemma Ensemble.density (x : Ensemble R A) (i : x.idx) : reduced (x.amp i) ∈ densities A :=
  ⟨posSemidef_self_mul_conjTranspose _, x.norm _⟩

omit [DecidableEq A] [DecidableEq R] in
lemma Ensemble.input_density (x : Ensemble R A) : x.input ∈ densities A :=
  average_density _ _ x.density

theorem ensemble_exists (ω : Matrix (R × A) (R × A) ℂ) (h : ω ∈ densities (R × A)) :
    ∃ x : Ensemble R A, x.state = ω := by
  obtain ⟨ψ,rfl⟩ := hasPurification ω h.1
  let f := fun i => Matrix.of (fun _ : Unit => ψ i)
  let X := fun i => reduced (f i)
  have hp (i) : (X i).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hs : ∑ i, X i = reduced ψ := by
    ext i j
    simp [X,f,reduced, Matrix.mul_apply, Matrix.sum_apply]
  let w := fun i => (X i).trace.re
  have hw (i) : 0 ≤ w i := (RCLike.nonneg_iff.mp (hp i).trace_nonneg).1
  have ht (i) : (w i : ℂ) = (X i).trace := by
    apply Complex.ext
    · rfl
    · exact (RCLike.nonneg_iff.mp (hp i).trace_nonneg).2.symm
  let s := Finset.univ.filter fun i => w i ≠ 0
  have hn (i : s) : w i ≠ 0 := (Finset.mem_filter.mp i.property).2
  let p : ProbDist s := ⟨fun i => w i,fun i => hw i,by
    refine (Finset.sum_attach s w).trans ?_
    rw [Finset.sum_filter_of_ne fun i _ hi => hi]
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,ht,← Matrix.trace_sum,hs,h.2,Complex.ofReal_one]⟩
  let a := fun i : s => Matrix.of (fun r d => (Real.sqrt (w i)⁻¹ : ℂ) * ψ i (r,d))
  have ha (i : s) : reduced (vectorize (a i)) = ((w i)⁻¹ : ℝ) • X i :=
    reduced_scale _ (inv_nonneg.mpr (hw i)) (f i)
  have hm (i : s) : (reduced (a i)).trace = 1 := by
    rw [← vector_trace, ha, real_smul_matrix, Matrix.trace_smul, ← ht, smul_eq_mul,
      Complex.ofReal_inv, inv_mul_cancel₀]
    exact_mod_cast hn i
  refine ⟨⟨s,inferInstance,p,a,hm⟩,?_⟩
  change ∑ i : s, (w i : ℂ) • reduced (vectorize (a i)) = _
  calc
    _ = ∑ i : s, X i := Finset.sum_congr rfl fun i _ => by
      rw [ha,← real_smul_matrix,smul_inv_smul₀ (hn i)]
    _ = ∑ i ∈ s, X i := Finset.sum_attach s X
    _ = ∑ i, X i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hz : w i = 0 := by simpa [s] using hi
      exact (hp i).trace_eq_zero_iff.mp (by rw [← ht,hz,Complex.ofReal_zero])
    _ = _ := hs

def refOutput (V : D → Matrix B E ℂ) (ψ : Matrix R D ℂ) :=
  complementaryState (fun d => (V d)ᵀ) ψ

omit [Fintype D] [DecidableEq D] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma flip_image (V : D → Matrix B E ℂ) :
    compUnits V = imageUnits (fun x => (V x)ᵀ) := by
  funext x y
  simp [compUnits, imageUnits, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]

omit [DecidableEq D] in
lemma ref_cut (V : D → Matrix B E ℂ) (ψ : Matrix R D ℂ) :
    -cond (refOutput V ψ) = ci V (reduced ψ) := by
  rw [refOutput,complementary_cond,ci,ci,flip_image (fun d => (V d)ᵀ),flip_image V]
  simp [sub_eq_add_neg,add_comm]

omit [DecidableEq R] [DecidableEq B] [DecidableEq E] in
lemma ref_density (V : D → Matrix B E ℂ) (hv : Isometry V) (ψ : Matrix R D ℂ)
    (hn : (reduced ψ).trace = 1) : refOutput V ψ ∈ densities (R × B) := by
  refine ⟨posSemidef_self_mul_conjTranspose _, ?_⟩
  have he : (refOutput V ψ).trace = (forgetR (refOutput V ψ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, forgetR, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [he,refOutput,complementaryState,dilate_environment,flip_image]
  simp only [Matrix.transpose_transpose,through_trace V hv,hn]

lemma neg_cond_average (conc : ConditionalConcavity) (p : ProbDist I)
    (W : I → Matrix (R × B) (R × B) ℂ) (hw : ∀ i, W i ∈ densities (R × B)) :
    -cond (average p.pmf W) ≤ ∑ i, p.pmf i * -cond (W i) := by
  have hc : ConcaveOn ℝ (densities (R × B)) cond := by
    refine ⟨convex_densities,?_⟩
    intro ρ hρ σ hσ a b ha hb h
    rw [real_smul_matrix,real_smul_matrix,show b = 1 - a by linarith]
    exact conc _ _ ρ σ hρ.1 hρ.2 hσ.1 hσ.2 a ha (by linarith)
  have hh := hc.le_map_sum (t := Finset.univ) (fun i _ => p.nonneg i) p.sum_one
    (fun i _ => hw i)
  simp only [real_smul_matrix,smul_eq_mul] at hh
  simp only [mul_neg,Finset.sum_neg_distrib]
  exact neg_le_neg hh

lemma neg_cond_pair (conc : ConditionalConcavity) (p : ProbDist I) (q : ProbDist J)
    (W : I → J → Matrix (R × B) (R × B) ℂ) (hw : ∀ i j, W i j ∈ densities (R × B)) :
    -cond (mixSite p.pmf q.pmf W) ≤ ∑ i, p.pmf i * ∑ j, q.pmf j * -cond (W i j) := by
  rw [mixSite_as_avg]
  refine (neg_cond_average conc p (fun i => average q.pmf (W i))
    (fun i => average_density _ _ (hw i))).trans ?_
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (neg_cond_average conc q _ (hw i)) (p.nonneg i)

omit [DecidableEq R] [DecidableEq S] in
lemma mixed_jensen (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (x : Ensemble R A) (y : Ensemble S D) :
    (∑ i, x.law.pmf i • ∑ j, y.law.pmf j •
      matrixTriple V (reduced (x.amp i)) (reduced (y.amp j))) ≤
        matrixTriple V x.input y.input := by
  have hh := (matrix_concave_left conc V L hv hl hd _ y.input_density).le_map_sum
    (t := Finset.univ) (fun i _ => x.law.nonneg i) x.law.sum_one (fun i _ => x.density i)
  simp only [real_smul_matrix] at hh
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hh
  have hk := (matrix_concave_right conc V L hv hl hd _ (x.density i)).le_map_sum
    (t := Finset.univ) (fun j _ => y.law.nonneg j) y.law.sum_one (fun j _ => y.density j)
  simp only [real_smul_matrix] at hk
  exact smul_le_smul_of_nonneg_left hk (x.law.nonneg i)

def mixedTriple (V : A × D → Matrix B E ℂ) (x : Ensemble R A) (y : Ensemble S D) : RateTriple :=
  (-cond (mixSite x.law.pmf y.law.pmf (fun i j =>
      refOutput (fixSender (reversed V) (y.amp j)) (x.amp i))),
   -cond (mixSite x.law.pmf y.law.pmf (fun i j =>
      refOutput (fixSender V (x.amp i)) (y.amp j))),
   -cond (mixSite x.law.pmf y.law.pmf (fun i j =>
      refOutput V (x.amp i ⊗ₖ y.amp j))))

omit [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [DecidableEq R] [DecidableEq S] in
lemma reduced_kron (ψ : Matrix R A ℂ) (φ : Matrix S D ℂ) :
    reduced (ψ ⊗ₖ φ) = reduced ψ ⊗ₖ reduced φ := by
  have h : (ψ ⊗ₖ φ)ᵀ = ψᵀ ⊗ₖ φᵀ := rfl
  rw [reduced,h,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  rfl

theorem mixed_domination (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    (x : Ensemble R A) (y : Ensemble S D) :
    mixedTriple V x y ≤ matrixTriple V x.input y.input := by
  refine le_trans ?_ (mixed_jensen conc V L hv hl hd x y)
  refine ⟨?_,?_,?_⟩
  · have ht := neg_cond_pair conc x.law y.law _ (fun i j =>
      ref_density _ (fixSender_isometry (reversed V) (reversed_isometry V hv) (y.amp j)
        (by rw [← reduced_trace,y.norm])) (x.amp i) (x.norm i))
    simp_rw [ref_cut] at ht
    simpa only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,matrixTriple,mixedTriple,
      fun i j => individual_eq (reversed V) (y.amp j) _ _ rfl (x.density i).1] using ht
  · have ht := neg_cond_pair conc x.law y.law _ (fun i j =>
      ref_density _ (fixSender_isometry V hv (x.amp i)
        (by rw [← reduced_trace,x.norm])) (y.amp j) (y.norm j))
    simp_rw [ref_cut] at ht
    simpa only [Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,matrixTriple,mixedTriple,
      fun i j => individual_eq V (x.amp i) _ _ rfl (y.density j).1] using ht
  · have ht := neg_cond_pair conc x.law y.law _ (fun i j =>
      ref_density V hv (x.amp i ⊗ₖ y.amp j) (by
        rw [reduced_kron,Matrix.trace_kronecker,x.norm,y.norm,one_mul]))
    simp_rw [ref_cut,reduced_kron] at ht
    simpa only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,matrixTriple,mixedTriple,
      fun i j => sumCut_eq_ci V _ (reduced (y.amp j)) (x.density i).1] using ht

/-- The union includes every finite reference dimension before convexification. -/
def mixedSet (V : A × D → Matrix B E ℂ) : Set RateTriple :=
  {τ | ∃ (R S : Type) (_hr : Fintype R) (_hs : Fintype S)
    (_dr : DecidableEq R) (_ds : DecidableEq S)
    (x : Ensemble R A) (y : Ensemble S D), τ = mixedTriple V x y}

lemma mixed_subset (conc : ConditionalConcavity)
    (V : A × D → Matrix B E ℂ) (L : B → Matrix E G ℂ)
    (hv : Isometry V) (hl : Isometry L) (hd : Degrades V L)
    [Nonempty A] [Nonempty D] [Nonempty B] (n : ℕ) :
    Q1Region (mixedSet (jointPowers (Fin n) V)) ⊆ Q1Region ((system V hv).Tblock n) := by
  apply closure_mono
  apply convexHull_mono
  refine Set.iUnion₂_subset fun τ ht => ?_
  obtain ⟨R,S,hr,hs,dr,ds,x,y,rfl⟩ := ht
  have hw := mixed_domination conc _ _ (jointPowers_isometry (I := Fin n) V hv)
    (powers_isometry L hl) (jointPowers_degrades V L hd) x y
  intro z hz
  exact Set.mem_iUnion₂.mpr ⟨matrixTriple (jointPowers (Fin n) V) x.input y.input,
    ⟨⟨x.input,x.input_density⟩,⟨y.input,y.input_density⟩,rfl⟩,
    pentagon_mono hw hz⟩

theorem sw_mixed_bound (ssa : StrongSubadditivity) (conc : ConditionalConcavity)
    (h : SwitchData) {n : ℕ} (hn : 0 < n) :
    ∀ z ∈ scaleRegion n (Q1Region (mixedSet (jointPowers (Fin n) switchV))),
      z.1 ≤ q1n b3 n ∧ q1n b3 n < q1Star b3 := by
  intro z hz
  have hw := mixed_subset conc switchV h.L sw_isometry h.isometry h.degradation n
  exact ⟨sw_ceiling ssa conc h hn z (Set.image_mono hw hz),(sw_intercept ssa conc h hn).2⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
