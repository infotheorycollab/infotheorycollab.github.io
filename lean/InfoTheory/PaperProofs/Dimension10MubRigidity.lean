import InfoTheory.PaperProofs.Dimension10MubRigiditySupport.Equations

/-! Quantitative rigidity from the finite left-inverse certificate.

The analytic estimates hold for all flat reference pairs with the prescribed
row overlaps. The numerical certificate is an input, not a Lean axiom.
The free-coordinate chart is represented by two padded arrays, so that its
Euclidean norm is exactly the Frobenius norm of the two arrays together. -/

noncomputable section
namespace InfoTheory.PaperProofs.Dimension10MubRigidity

abbrev Array10 := Idx → Weights
def FlatRows (H : Array10) := ∀ i k, ‖H i k‖ = 1
def Orth (H : Array10) := ∀ i j, i < j → overlap (H i) (H j) = 0
def Unbiased (H K : Array10) := ∀ i j, ‖overlap (H i) (K j)‖ ^ 2 = 10
def pert (H : Array10) (a : Phases) : Array10 := fun i => turn (H i) (a i)
def Fixed (a b : Phases) := (∀ j, a 0 j = 0) ∧ (∀ i, a i 0 = 0) ∧ (∀ i, b i 0 = 0)

def Ju (H : Array10) (a : Phases) (i j : Idx) :=
  linearSum (rowProduct (H i) (H j)) (a i) (a j)
def Jc (H K : Array10) (a b : Phases) (i j : Idx) :=
  crossLinear (overlap (H i) (K j)) (rowProduct (H i) (K j)) (a i) (b j)
def sqU (f : Idx → Idx → ℂ) := ∑ i, ∑ j, if i < j then ‖f i j‖^2 else 0
def sqC (g : Idx → Idx → ℝ) := ∑ i, ∑ j, g i j ^ 2
def radius (a b : Phases) := Real.sqrt (total a + total b)

def LeftBound (H K : Array10) : Prop :=
  ∀ a b, Fixed a b → 0.9996 * radius a b ≤
    8.05 * Real.sqrt (sqU (Ju H a) + sqU (Ju K b)) +
    1.66 * Real.sqrt (sqC (Jc H K a b))

theorem weights_unit {H K : Array10} (h : FlatRows H) (k : FlatRows K) (i j l : Idx) :
    ‖rowProduct (H i) (K j) l‖ = 1 := by simp [rowProduct, h i l, k j l]

theorem total_nn (a : Phases) : 0 ≤ total a :=
  Finset.sum_nonneg fun _ _ => energy_nn _

theorem total_zero {a : Phases} (h : total a ≤ 0) : a = 0 := by
  funext i j
  have hi := (energy_le_total a i).trans h
  have hj : a i j ^ 2 ≤ energy (a i) :=
    Finset.single_le_sum (f := fun k => a i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  change a i j = 0
  nlinarith

theorem radius_zero {a b : Phases} (h : radius a b ≤ 0) : a = 0 ∧ b = 0 := by
  have h' : radius a b ^ 2 = total a + total b :=
    Real.sq_sqrt (add_nonneg (total_nn _) (total_nn _))
  have hn : 0 ≤ radius a b := Real.sqrt_nonneg _
  rw [le_antisymm h hn] at h'
  exact ⟨total_zero (by linarith [total_nn b]), total_zero (by linarith [total_nn a])⟩

theorem zero_defect {H K : Array10} (cert : LeftBound H K) (a b : Phases)
    (hf : Fixed a b) (u : ∀ i j, i < j → Ju H a i j = 0)
    (v : ∀ i j, i < j → Ju K b i j = 0) (c : ∀ i j, Jc H K a b i j = 0) :
    a = 0 ∧ b = 0 := by
  have hu (f : Idx → Idx → ℂ) (h : ∀ i j, i < j → f i j = 0) : sqU f = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split
    · next hij => simp [h i j hij]
    · rfl
  have hl := cert a b hf
  simp [hu _ u, hu _ v, sqC, c] at hl
  exact radius_zero (by linarith)

theorem u_bound {H : Array10} (hh : FlatRows H) (ho : Orth H) (a : Phases)
    (hp : Orth (pert H a)) : sqU (Ju H a) ≤ 9 * total a ^ 2 := by
  apply unit_total
  intro i j hij
  have he := (unit_zero (H i) (H j) (a i) (a j) (ho i j hij)).mp (hp i j hij)
  have h := unit_error _ (weights_unit hh hh i j) (a i) (a j)
  rw [he, zero_sub, norm_neg] at h
  exact h

theorem c_bound {H K : Array10} (hh : FlatRows H) (hk : FlatRows K) (ho : Unbiased H K)
    (a b : Phases) (hp : Unbiased (pert H a) (pert K b)) :
    sqC (Jc H K a b) ≤ (Real.sqrt 10 * (Real.sqrt 10 + 10) * (total a + total b))^2 := by
  apply cross_total
  intro i j
  have he := (cross_zero (H i) (K j) (a i) (b j)).mp (hp i j)
  have hz : ‖overlap (H i) (K j)‖ = Real.sqrt 10 := by
    rw [← ho i j, Real.sqrt_sq (norm_nonneg _)]
  have h := cross_error _ hz _ (weights_unit hh hk i j) (a i) (b j)
  rw [he, zero_sub, abs_neg] at h
  exact h

theorem local_rigidity {H K : Array10} (hh : FlatRows H) (hk : FlatRows K)
    (h₁ : Orth H) (h₂ : Orth K) (h₃ : Unbiased H K) (cert : LeftBound H K)
    (a b : Phases) (hf : Fixed a b) (hp : Orth (pert H a)) (hq : Orth (pert K b))
    (hr : Unbiased (pert H a) (pert K b)) (hx : radius a b ≤ 1/94) :
    a = 0 ∧ b = 0 := by
  have ha := total_nn a
  have hb := total_nn b
  have hu : Real.sqrt (sqU (Ju H a) + sqU (Ju K b)) ≤ 3 * (total a + total b) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [u_bound hh h₁ a hp, u_bound hk h₂ b hq]⟩
  have hc := Real.sqrt_le_sqrt (c_bound hh hk h₃ a b hr)
  rw [Real.sqrt_sq (by positivity)] at hc
  have hs : Real.sqrt 10 ≤ 3.16228 := by rw [Real.sqrt_le_iff]; norm_num
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul hs (show Real.sqrt 10 + 10 ≤ 3.16228 + 10 by linarith)
      (by positivity) (by norm_num)) (add_nonneg ha hb)
  have he : radius a b ^ 2 = total a + total b := Real.sq_sqrt (add_nonneg ha hb)
  have hn : 0 ≤ radius a b := Real.sqrt_nonneg _
  apply radius_zero
  linarith only [he, hu, hc, cert a b hf, h₄, mul_le_mul_of_nonneg_right hx hn]


/-- The argument chart is continuous at the reference pair of ratios. -/
theorem chart_continuous (i : Fin 20) (j : Idx) :
    ContinuousAt (fun z : Stack => Complex.arg (canonical z i j)) (1 : Stack) := by
  have h : Continuous (fun z : Stack => (canonical z i j : ℂ)) := by
    unfold canonical
    fun_prop
  have he : (canonical (1 : Stack) i j : ℂ) = 1 := by simp [canonical]
  have hm : (canonical (1 : Stack) i j : ℂ) ∈ Complex.slitPlane := by simp [he]
  exact (Complex.continuousAt_arg hm).tendsto.comp (h.tendsto 1)

open Filter Topology

/-- Transport the explicit gauge ball through an open quotient map. -/
theorem isolated_class {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y) (hq : IsOpenMap q) (x : X) (a b : X → Phases)
    (hc : ContinuousAt (fun z => radius (a z) (b z)) x) (h₀ : radius (a x) (b x) = 0)
    (hrep : ∀ z, a z = 0 → b z = 0 → q z = q x)
    {H K : Array10} (hh : FlatRows H) (hk : FlatRows K)
    (h₁ : Orth H) (h₂ : Orth K) (h₃ : Unbiased H K) (cert : LeftBound H K)
    (hf : ∀ z, Fixed (a z) (b z)) (hp : ∀ z, Orth (pert H (a z)))
    (ht : ∀ z, Orth (pert K (b z))) (hr : ∀ z, Unbiased (pert H (a z)) (pert K (b z))) :
    IsOpen ({q x} : Set Y) := by
  have hsmall : ∀ᶠ z in 𝓝 x, radius (a z) (b z) < 1/94 :=
    hc.eventually (gt_mem_nhds (by change radius (a x) (b x) < 1/94; rw [h₀]; norm_num))
  obtain ⟨U, hU, hOpen, hx⟩ := mem_nhds_iff.mp hsmall
  have he : q '' U = {q x} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h : radius (a z) (b z) < 1/94 := hU hz
      obtain ⟨ha, hb⟩ := local_rigidity hh hk h₁ h₂ h₃ cert _ _ (hf z) (hp z)
        (ht z) (hr z) h.le
      exact hrep z ha hb
    · rintro rfl
      exact ⟨x, hx, rfl⟩
  rw [← he]
  exact hq _ hOpen


/-- The exhaustive numerical claim is confined to the normalized boxes
that survive the coarse threshold and symmetry cuts. -/
def Boxes (A B : Op) : Prop :=
  ∀ q : Word, q 9 = 0 →
    max (R A (root q)) (R B (root q)) ≤ 0.90 + 2.2586 →
    (∀ p, Image A B q p → idx q ≤ idx p) →
    ∀ u : Angles, (∀ j, |u j| ≤ Real.pi/8) →
    0.90 < max (R A (nearby q u)) (R B (nearby q u))

theorem torus_gap {A B : Op} (ha : Scaled A) (hb : Scaled B) (h : Boxes A B) (t : Angles) :
    0.90 < max (R A (torus t)) (R B (torus t)) := by
  by_contra! hs
  obtain ⟨q, ⟨h₀, hq, u, hu, he, hf⟩, hm⟩ := coarse A B ha hb t _ hs
  have hh := h q h₀ hq hm u hu
  rw [he, hf] at hh
  exact hh.not_ge hs

def normalize (A : Op) : Op := level • A

theorem unit_scale (A : Op) (z : Vec) :
    residual level (normalize A (level • z)) = (1/10) * R A z := by
  have hl : 0 ≤ level := by unfold level; positivity
  have hs : level * level = 1/10 := by
    unfold level
    rw [div_mul_div_comm, ← sq (Real.sqrt 10), Real.sq_sqrt (by norm_num), one_mul]
  have ht : level = (1/10) * Real.sqrt 10 := by
    rw [← hs, mul_assoc]
    have h : level * Real.sqrt 10 = 1 := by
      unfold level
      rw [div_mul_cancel₀ _ (by positivity)]
    rw [h, mul_one]
  have he : deviation level (normalize A (level • z)) =
      (1/10 : ℝ) • deviation (Real.sqrt 10) (A z) := by
    ext j : 1
    change ‖(level • A (level • z)) j‖ - level = (1/10 : ℝ) * (‖A z j‖ - Real.sqrt 10)
    rw [A.map_smul_of_tower]
    change ‖level • level • (A z j)‖ - level = _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl, ← mul_assoc, hs,
      mul_sub, ← ht]
  unfold R residual
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]

theorem flat_gap {A B : Op} (ha : Scaled A) (hb : Scaled B) (h : Boxes A B) :
    Gap (normalize A) (normalize B) := by
  intro x hx
  let t : Angles := fun j => Complex.arg (x j)
  have he : x = level • torus t := by
    ext j : 1
    change x j = (level : ℂ) * cis (Complex.arg (x j))
    rw [← hx j]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  rw [he, unit_scale, unit_scale]
  have hm := torus_gap ha hb h t
  rw [lt_max_iff] at hm ⊢
  rcases hm with hm | hm
  · left; linarith
  · right; linarith


def margin (A B : Op) (x : Vec) := max (residual level (A x)) (residual level (B x))

theorem flat_compact : IsCompact {x : Vec | Flat x} := by
  have hc : IsClosed {x : Vec | Flat x} := by
    unfold Flat
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset hc ?_
  intro x hx
  change Flat x at hx
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq]
  unfold Flat at hx
  simp_rw [hx]
  norm_num [level, div_pow, Real.sq_sqrt]

theorem attained_bracket (A B : Op) (h : Gap A B) (w : Vec) (hw : Flat w)
    (hub : margin A B w ≤ 0.10545) :
    ∃ x, Flat x ∧ IsMinOn (margin A B) {y | Flat y} x ∧
      0.09 < margin A B x ∧ margin A B x ≤ 0.10545 := by
  have hc (T : Op) : Continuous (fun z => residual level (T z)) := by
    unfold residual deviation
    fun_prop
  obtain ⟨x, hx, hm⟩ := flat_compact.exists_isMinOn ⟨w, hw⟩ ((hc A).max (hc B)).continuousOn
  exact ⟨x, hx, hm, h x hx, (hm hw).trans hub⟩

open scoped ComplexConjugate

abbrev CMat := Idx → Idx → Circle
abbrev Pair10 := CMat × CMat
abbrev Factors := Idx → Circle
abbrev Perm10 := Equiv.Perm Idx

def entries (A : CMat) : Array10 := fun i j => A i j

def rowsOK (A : CMat) := ∀ i j, i ≠ j → overlap (entries A i) (entries A j) = 0

def isTriple (p : Pair10) :=
  rowsOK p.1 ∧ rowsOK p.2 ∧ Unbiased (entries p.1) (entries p.2)

def monomial (σ τ : Perm10) (r c : Factors) (A : CMat) : CMat :=
  fun i j => r i * c j * A (σ i) (τ j)

def actPair (σ ρ τ : Perm10) (r s c : Factors) (p : Pair10) : Pair10 :=
  (monomial σ τ r c p.1, monomial ρ τ s c p.2)

def sameClass (p q : Pair10) : Prop :=
  ∃ σ ρ τ r s c, actPair σ ρ τ r s c p = q

theorem transformed_overlap (A B : CMat) (σ ρ τ : Perm10) (r s c : Factors) (i j : Idx) :
    overlap (entries (monomial σ τ r c A) i) (entries (monomial ρ τ s c B) j) =
      (r i : ℂ) * conj (s j : ℂ) * overlap (entries A (σ i)) (entries B (ρ j)) := by
  unfold overlap
  rw [← Equiv.sum_comp τ (rowProduct (entries A (σ i)) (entries B (ρ j))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (c k : ℂ) * conj (c k : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  simp only [rowProduct, entries, monomial, Circle.coe_mul, map_mul]
  calc
    _ = ((c k : ℂ) * conj (c k : ℂ)) * ((r i : ℂ) * conj (s j : ℂ) *
        ((A (σ i) (τ k) : ℂ) * conj (B (ρ j) (τ k) : ℂ))) := by ring
    _ = _ := by rw [hc, one_mul]

theorem act_valid {p : Pair10} (hp : isTriple p) (σ ρ τ : Perm10) (r s c : Factors) :
    isTriple (actPair σ ρ τ r s c p) := by
  have aux (A : CMat) (h : rowsOK A) (π : Perm10) (v : Factors) :
      rowsOK (monomial π τ v c A) := by
    intro i j hij
    rw [transformed_overlap, h _ _ (π.injective.ne hij), mul_zero]
  refine ⟨aux _ hp.1 _ _, aux _ hp.2.1 _ _, ?_⟩
  intro i j
  simp only [actPair, transformed_overlap, norm_mul, Complex.norm_conj, Circle.norm_coe,
    one_mul]
  exact hp.2.2 _ _

def colFix (H A : CMat) : Factors := fun j => H 0 j / A 0 j
def rowFix (H A : CMat) (c : Factors) : Factors := fun i => H i 0 / (c 0 * A i 0)

def aligned (H A : CMat) (c : Factors) :=
  monomial (Equiv.refl _) (Equiv.refl _) (rowFix H A c) c A

def anglesOf (H A : CMat) (c : Factors) : Phases :=
  fun i j => Complex.arg ((aligned H A c i j / H i j : Circle) : ℂ)

theorem angles_correct (H A : CMat) (c : Factors) :
    pert (entries H) (anglesOf H A c) = entries (aligned H A c) := by
  funext i j
  change (H i j : ℂ) * (Circle.exp (Complex.arg
    ((aligned H A c i j / H i j : Circle) : ℂ)) : ℂ) = _
  rw [Circle.exp_arg, ← Circle.coe_mul, mul_div_cancel]
  rfl

theorem angles_fixed (H K A B : CMat) :
    Fixed (anglesOf H A (colFix H A)) (anglesOf K B (colFix H A)) := by
  have col (G C : CMat) (c : Factors) (i : Idx) : anglesOf G C c i 0 = 0 := by
    apply Circle.arg_eq_zero.mpr
    simp only [aligned, monomial, rowFix, Equiv.refl_apply]
    rw [mul_assoc, div_mul_cancel, div_self']
  refine ⟨?_, col _ _ _, col _ _ _⟩
  intro j
  apply Circle.arg_eq_zero.mpr
  simp only [aligned, monomial, rowFix, colFix, Equiv.refl_apply]
  rw [div_mul_cancel, div_self', one_mul, div_mul_cancel, div_self']

theorem aligned_zero {H A : CMat} {c : Factors} (h : anglesOf H A c = 0) :
    aligned H A c = H := by
  funext i j
  apply div_eq_one.mp
  apply Circle.arg_eq_zero.mp
  exact congrFun (congrFun h i) j

def anglePair (q p : Pair10) : Phases × Phases :=
  (anglesOf q.1 p.1 (colFix q.1 p.1), anglesOf q.2 p.2 (colFix q.1 p.1))

theorem anglesAt (q : Pair10) : ContinuousAt (anglePair q) q ∧ anglePair q q = (0, 0) := by
  have point (H : CMat) (i j : Idx) :
      (aligned H H (colFix q.1 q.1) i j / H i j : Circle) = 1 := by
    simp [aligned, monomial, colFix, rowFix]
  have aux (f : Pair10 → CMat) (hf : Continuous f) :
      ContinuousAt (fun p => anglesOf (f q) (f p) (colFix q.1 p.1)) q := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    let g := fun p : Pair10 =>
      ((aligned (f q) (f p) (colFix q.1 p.1) i j / f q i j : Circle) : ℂ)
    have hg : Continuous g := by
      unfold g aligned monomial rowFix colFix
      fun_prop
    have hm : g q ∈ Complex.slitPlane := by
      unfold g
      rw [point, Circle.coe_one]
      simp
    exact (Complex.continuousAt_arg hm).tendsto.comp (hg.tendsto q)
  exact ⟨(aux Prod.fst continuous_fst).prodMk (aux Prod.snd continuous_snd),
    Prod.ext (by funext i j; simp [anglePair, anglesOf, point])
      (by funext i j; simp [anglePair, anglesOf, point])⟩

theorem collapse {q p : Pair10} (hq : isTriple q) (hp : isTriple p)
    (cert : LeftBound (entries q.1) (entries q.2))
    (h : radius (anglePair q p).1 (anglePair q p).2 ≤ 1/94) :
    ∃ r s c, actPair (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) r s c p = q := by
  let c := colFix q.1 p.1
  let r := rowFix q.1 p.1 c
  let s := rowFix q.2 p.2 c
  let e : Perm10 := Equiv.refl _
  have ht := act_valid hp e e e r s c
  have u {A : CMat} (ha : rowsOK A) : Orth (entries A) :=
    fun i j hij => ha i j (ne_of_lt hij)
  have v (A : CMat) : FlatRows (entries A) := fun i j => Circle.norm_coe _
  obtain ⟨ha, hb⟩ := local_rigidity (v q.1) (v q.2) (u hq.1) (u hq.2.1) hq.2.2
    cert _ _ (angles_fixed q.1 q.2 p.1 p.2)
    (by rw [angles_correct]; exact u ht.1)
    (by rw [angles_correct]; exact u ht.2.1)
    (by rw [angles_correct, angles_correct]; exact ht.2.2) h
  exact ⟨r, s, c, Prod.ext (aligned_zero ha) (aligned_zero hb)⟩

theorem combine (p : Pair10) (σ ρ τ : Perm10) (r s c u v d : Factors) :
    actPair (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) u v d (actPair σ ρ τ r s c p) =
      actPair σ ρ τ (u*r) (v*s) (d*c) p := by
  apply Prod.ext <;> funext i j <;>
    simp only [actPair, monomial, Pi.mul_apply, Equiv.refl_apply] <;> ac_rfl

/-- The full preimage of the point of the moduli space is open.
The class includes independent row permutations and phases, and a shared
column permutation and phases, with all three bases ordered. -/
theorem open_preimage (q : Pair10) (hq : isTriple q)
    (cert : LeftBound (entries q.1) (entries q.2)) :
    IsOpen {p : {p : Pair10 // isTriple p} | sameClass p.val q} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨σ, ρ, τ, r, s, c, he⟩
  let f := fun z : {p : Pair10 // isTriple p} => actPair σ ρ τ r s c z.val
  have hc : Continuous f := by unfold f actPair monomial; fun_prop
  have h₀ : f p = q := he
  let g := fun z : Phases × Phases => radius z.1 z.2
  have hg : Continuous g := by unfold g radius total energy; fun_prop
  have ha := anglesAt q
  have ha' : ContinuousAt (anglePair q) (f p) := by rw [h₀]; exact ha.1
  have small : ∀ᶠ z in 𝓝 p, g (anglePair q (f z)) < 1/94 := by
    have hlim := (hg.tendsto _).comp (ha'.tendsto.comp (hc.tendsto p))
    have hlt : g (anglePair q (f p)) < 1/94 := by
      rw [h₀, ha.2]
      simp [g, radius, total, energy]
    exact hlim.eventually (gt_mem_nhds hlt)
  filter_upwards [small] with z hz
  obtain ⟨u, v, d, hx⟩ := collapse hq (act_valid z.property σ ρ τ r s c) cert hz.le
  rw [combine] at hx
  exact ⟨σ, ρ, τ, u*r, v*s, d*c, hx⟩

run_cmd do
  for result in #[``weights_unit, ``total_nn, ``total_zero, ``radius_zero, ``zero_defect, ``u_bound, ``c_bound, ``local_rigidity, ``chart_continuous, ``isolated_class, ``torus_gap, ``unit_scale, ``flat_gap, ``flat_compact, ``attained_bracket,
      ``transformed_overlap, ``act_valid, ``angles_correct, ``angles_fixed,
      ``aligned_zero, ``anglesAt, ``collapse, ``combine, ``open_preimage] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dimension10MubRigidity
