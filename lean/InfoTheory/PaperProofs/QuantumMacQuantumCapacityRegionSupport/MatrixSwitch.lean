import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixSectors
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.Theorem3Switch

/-! # Switch channel evaluated on arbitrary sector laws

The only channel-specific entropy data are identities of finite matrices.
The separate exact arithmetic check constructs the disjoint supports in
`FlatRanks`. The probability laws and block length are unrestricted.
-/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel

variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H]

def FlatRanks (W : I → Matrix H H ℂ) (d : I → ℕ) : Prop :=
  ∃ S : I → Finset H, (∀ i, 0 < d i) ∧ (∀ i, (S i).card = d i) ∧
    (∀ i j a, a ∈ S i → a ∈ S j → i = j) ∧
    ∀ i, W i = Matrix.diagonal (fun a => if a ∈ S i then (d i : ℂ)⁻¹ else 0)

lemma flat_scalar (w : ℝ) (hw : 0 ≤ w) (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * negPLogP (w / d) = negPLogP w + w * log2 d := by
  rcases hw.eq_or_lt with h | h
  · simp [← h, negPLogP]
  have h' : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [negPLogP, not_le.mpr h, not_le.mpr (div_pos h h'), ↓reduceIte, log2,
    Real.log_div h.ne' h'.ne']
  field_simp
  ring

lemma FlatRanks.entropy_average {W : I → Matrix H H ℂ} {d : I → ℕ} (h : FlatRanks W d)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    entropy (average w W) = ∑ i, (negPLogP (w i) + w i * log2 (d i)) := by
  obtain ⟨S,hd,hc,hs,he⟩ := h
  let z := fun i a => if a ∈ S i then w i / d i else 0
  let p := fun a => ∑ i, z i a
  have hm : average w W = Matrix.diagonal (fun a => (p a : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [average, he, p, z, Matrix.sum_apply, div_eq_mul_inv, apply_ite Complex.ofReal]
    · simp [average, he, Matrix.sum_apply, Matrix.diagonal_apply_ne _ hab]
  have hz (a : H) : negPLogP (p a) = ∑ i, negPLogP (z i a) := by
    by_cases ha : ∃ i, a ∈ S i
    · obtain ⟨i, hi⟩ := ha
      have hh (j : I) (_ : j ∈ Finset.univ) (hne : j ≠ i) : z j a = 0 :=
        ite_eq_right (fun hj => hne (hs _ _ _ hj hi))
      unfold p
      rw [Finset.sum_eq_single_of_mem i (mem_univ i) hh,
        Finset.sum_eq_single_of_mem i (mem_univ i) (fun j hj hne => by
          simp [hh j hj hne, negPLogP])]
    · push Not at ha
      simp [p, z, ha, negPLogP]
  rw [hm, entropy_spectrum _ _ p (Matrix.charpoly_diagonal _)]
  · simp_rw [hz]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx (a : H) : negPLogP (z i a) =
        if a ∈ S i then negPLogP (w i / d i) else 0 := by
      by_cases ha : a ∈ S i <;> simp [z, ha, negPLogP]
    simp_rw [hx]
    rw [← Finset.sum_filter]
    simp [hc, flat_scalar _ (hw i) _ (hd i)]
  · show (Matrix.diagonal (fun a => (p a : ℂ)))ᴴ = _
    simp [Matrix.diagonal_conjTranspose]

abbrev Flag := Fin 2 × Fin 2
abbrev SwOut := Fin 4 × Fin 6
def switchV (x : Fin 3 × Fin 5) : Matrix SwOut SwOut ℂ := Matrix.of fun b e => V_sw x (b,e)

lemma sw_isometry : Isometry switchV := by
  intro x y
  have h := V_sw_isometry x y
  rw [Fintype.sum_prod_type] at h
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => mul_comm _ _

lemma sw_off_left : OffSector switchV sector1 := by
  intro a a' b b' h
  ext e f
  exact V_sw_inter_sector_decoherence (a,b) (a',b') (fun he => h (congrArg Prod.fst he)) e f

lemma sw_off_right : OffSector (reversed switchV) sector2 := by
  intro b b' a a' h
  ext e f
  exact V_sw_inter_sector_decoherence (a,b) (a',b') (fun he => h (congrArg Prod.snd he)) e f

def swRef1 (i : Flag) :=
  siteState (exchange (reversed switchV)) (sectorAmp sector1) (lettersState (sectorAmp sector2)) i.1 i.2

def swRef2 (i : Flag) :=
  siteState (exchange switchV) (sectorAmp sector2) (lettersState (sectorAmp sector1)) i.2 i.1

def swInput (i : Flag) := lettersState (sectorAmp sector1) i.1 ⊗ₖ lettersState (sectorAmp sector2) i.2

def swB (i : Flag) := through (imageUnits switchV) (swInput i)
def swE (i : Flag) := through (compUnits switchV) (swInput i)

def ranks (r s : ℕ) (i : Flag) : ℕ := if i.1 = 0 then (if i.2 = 0 then r else 6)
  else if i.2 = 0 then 2 else s

structure SwitchMatrices : Prop where
  first : FlatRanks swRef1 (ranks 8 1)
  second : FlatRanks swRef2 (ranks 8 3)
  receiver : FlatRanks swB (ranks 4 3)
  environment : FlatRanks swE (ranks 4 1)
  forget_first : ∀ i, forgetR (swRef1 i) = swE i
  forget_second : ∀ i, forgetR (swRef2 i) = swE i

def weights (p q : ProbDist (Fin 2)) (i : Flag) := p.pmf i.1 * q.pmf i.2

lemma forget_avg {R E : Type} [Fintype R] (w : I → ℝ)
    (W : I → Matrix (R × E) (R × E) ℂ) :
    forgetR (average w W) = average w (fun i => forgetR (W i)) := by
  ext a b
  simp only [average, forgetR, Matrix.sum_apply, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma sector_psd {A : Type} [Fintype A] [DecidableEq A] (l : A → Fin 2)
    (p : ProbDist (Fin 2)) : (prepared (sectorAmp l) p).PosSemidef :=
  posSemidef_sum _ (fun i _ => (posSemidef_self_mul_conjTranspose _).smul
    (Complex.zero_le_real.mpr (p.nonneg i)))

lemma sw_cut1 (p q : ProbDist (Fin 2)) :
    individual (reversed switchV) (prepared (sectorAmp sector2) q) (prepared (sectorAmp sector1) p) =
      cond (average (weights p q) swRef1) := by
  rw [individual_as_cond _ _ _ _ (sector_psd sector2 q)
    (show reduced (superpose p.pmf (sectorAmp sector1)) = prepared (sectorAmp sector1) p from
      reduced_superpose _ p.nonneg _ (sector_orthogonal sector1))]
  unfold prepared
  rw [output_superpose _ _ p.nonneg _ (killed_sectors sw_off_left)]
  simp only [average, Fintype.sum_prod_type, weights, swRef1, siteState, mixSite]

lemma sw_cut2 (p q : ProbDist (Fin 2)) :
    individual switchV (prepared (sectorAmp sector1) p) (prepared (sectorAmp sector2) q) =
      cond (average (weights p q) swRef2) := by
  rw [individual_as_cond _ _ _ _ (sector_psd sector1 p)
    (show reduced (superpose q.pmf (sectorAmp sector2)) = prepared (sectorAmp sector2) q from
      reduced_superpose _ q.nonneg _ (sector_orthogonal sector2))]
  unfold prepared
  have hr : reversed (reversed switchV) = switchV := rfl
  have hk := killed_sectors sw_off_right
  rw [hr] at hk
  rw [output_superpose _ _ q.nonneg _ hk]
  unfold mixSite
  rw [Finset.sum_comm]
  simp only [average, Fintype.sum_prod_type, weights, swRef2, siteState, mul_comm]

lemma sw_cut12 (p q : ProbDist (Fin 2)) :
    sumCut switchV (prepared (sectorAmp sector1) p) (prepared (sectorAmp sector2) q) =
      entropy (average (weights p q) swB) - entropy (average (weights p q) swE) := by
  rw [sumCut_eq_ci _ _ _ (sector_psd sector1 p)]
  simp only [ci, prepared, average, sum_kron, kron_sum, Matrix.smul_kronecker,
    Matrix.kronecker_smul, map_sum, map_smul, Fintype.sum_prod_type, weights, swB, swE, swInput,
    Complex.ofReal_mul, mul_smul, Finset.smul_sum]
  apply congrArg₂ (· - ·)
  all_goals
    apply congrArg entropy
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma flat_difference {K : Type} [Fintype K] [DecidableEq K]
    {W : Flag → Matrix H H ℂ} {Z : Flag → Matrix K K ℂ}
    {d e : Flag → ℕ} (hw : FlatRanks W d) (hz : FlatRanks Z e) (p q : ProbDist (Fin 2)) :
    entropy (average (weights p q) W) - entropy (average (weights p q) Z) =
      ∑ i, weights p q i * (log2 (d i) - log2 (e i)) := by
  have hn (i) : 0 ≤ weights p q i := mul_nonneg (p.nonneg _) (q.nonneg _)
  rw [hw.entropy_average _ hn, hz.entropy_average _ hn, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sw_triple (h : SwitchMatrices) (p q : ProbDist (Fin 2)) :
    matrixTriple switchV (prepared (sectorAmp sector1) p) (prepared (sectorAmp sector2) q) =
      switchTriple b3 (p.pmf 0) (q.pmf 0) := by
  have hf (p : ProbDist (Fin 2)) : p.pmf 1 = 1 - p.pmf 0 := by
    have ht := p.sum_one
    rw [Fin.sum_univ_two] at ht
    linarith
  have h84 : log2 8 - log2 4 = 1 := by
    unfold log2
    rw [show (8:ℝ) = 2*4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hd := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    field_simp
    ring
  have h31 : log2 3 - log2 1 = b3 := by simp [b3, log2]
  rw [matrixTriple, sw_cut1, sw_cut2, sw_cut12, cond, cond, forget_avg, forget_avg]
  simp_rw [h.forget_first, h.forget_second]
  rw [flat_difference h.first h.environment, flat_difference h.second h.environment,
    flat_difference h.receiver h.environment]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, weights, ranks, hf, h84, h31, switchTriple]
  ring

def twoLaw (v : ℝ) (h : v ∈ Set.Icc (0:ℝ) 1) : ProbDist (Fin 2) where
  pmf i := if i = 0 then v else 1 - v
  nonneg _ := by split <;> first | exact h.1 | exact sub_nonneg.mpr h.2
  sum_one := by simp [Fin.sum_univ_two]

lemma law_mem (p : ProbDist (Fin 2)) : p.pmf 0 ∈ Set.Icc (0:ℝ) 1 := by
  have h := p.sum_one
  rw [Fin.sum_univ_two] at h
  exact ⟨p.nonneg 0, by linarith [p.nonneg 1]⟩

lemma sw_set (h : SwitchMatrices) :
    sectorSet switchV (sectorAmp sector1) (sectorAmp sector2) = switchT1Sec b3 := by
  ext z
  constructor
  · rintro ⟨p,q,rfl⟩
    exact ⟨_,_,(law_mem p).1,(law_mem p).2,(law_mem q).1,(law_mem q).2,sw_triple h p q⟩
  · rintro ⟨x,y,hx,hx',hy,hy',rfl⟩
    refine ⟨twoLaw x ⟨hx,hx'⟩,twoLaw y ⟨hy,hy'⟩,?_⟩
    rw [sw_triple h]
    rfl

def swSystem := system switchV sw_isometry

structure SwitchData where
  matrices : SwitchMatrices
  p : ProbDist (Fin 8)
  q : ProbDist (Fin 72)
  U : Fin 8 → Matrix (Fin 3) (Fin 3) ℂ
  W : Fin 8 → Matrix SwOut SwOut ℂ
  T : Fin 72 → Matrix (Fin 5) (Fin 5) ℂ
  Z : Fin 72 → Matrix SwOut SwOut ℂ
  L : SwOut → Matrix SwOut SwOut ℂ
  left : LocalDesign switchV sector1 p U W
  right : LocalDesign (reversed switchV) sector2 q T Z
  isometry : Isometry L
  degradation : Degrades switchV L

theorem sw_region (ssa : StrongSubadditivity) (pure : PureSSA) (conc : ConditionalConcavity)
    (h : SwitchData) :
    swSystem.CQ = swSystem.QTS ∧ swSystem.QTS =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + (q.1 + q.2) / b3 ≤ 1} := by
  obtain ⟨ha,hb⟩ := matrix_sector_region ssa pure conc h.left h.right sw_off_left sw_off_right
    h.L sw_isometry h.isometry h.degradation
  rw [sw_set h.matrices, switch35_exact_region (by linarith [b3_gt_one])] at hb
  exact ⟨ha,hb⟩

lemma sw_dom (ssa : StrongSubadditivity) (conc : ConditionalConcavity)
    (h : SwitchData) (n : ℕ) (τ : RateTriple) (ht : τ ∈ swSystem.Tblock n) :
    ∃ p q : Fin n → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ i, q i ∈ Set.Icc (0:ℝ) 1) ∧
      τ ≤ ∑ i, switchTriple b3 (p i) (q i) := by
  obtain ⟨a,b,rfl⟩ := ht
  change Block (Fin 3) n at a
  change Block (Fin 5) n at b
  have hd1 := h.left.asDesign sw_off_left
  have hd2 := h.right.asDesign sw_off_right
  obtain ⟨x,y,hw⟩ := designs_dom hd1 hd2 conc h.L sw_isometry h.isometry h.degradation
    _ _ a.property b.property
  have hh := hw.trans (sector_slot ssa hd1 hd2 h.L sw_isometry h.isometry h.degradation x y)
  simp_rw [sw_triple h.matrices] at hh
  exact ⟨_,_,fun i => law_mem (marginalLaw x i),fun i => law_mem (marginalLaw y i),hh⟩

lemma sw_upper {n : ℕ} (hn : 0 < n) (p q : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (r : ℝ) (h1 : r ≤ ∑ i, (switchTriple b3 (p i) (q i)).1)
    (h12 : r ≤ ∑ i, (switchTriple b3 (p i) (q i)).2.2) :
    r ≤ q1n b3 n * n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hb : 0 < b3 := by linarith [b3_gt_one]
  let s := (∑ i, p i * q i) / (n:ℝ)
  have hs : s ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (hq i).1)
      hn'.le, (div_le_iff₀ hn').mpr ?_⟩
    have hh : ∑ i, p i * q i ≤ ∑ _ : Fin n, (1:ℝ) :=
      Finset.sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_right (hp i).2 (hq i).1).trans (by simpa using (hq i).2)
    simpa using hh
  obtain ⟨_,_,_,_,hm,_⟩ := switch35_closed_form_and_non_truncation b3_gt_one hn
    (n_q1Star_not_nat n hn)
  refine (div_le_iff₀ hn').mp ((le_min (div_le_div_of_nonneg_right h1 hn'.le) ?_).trans
    (hm s hs))
  have hh := switch35_slot_upper_bound hb hn p q (fun i => (hp i).1) (fun i => (hp i).2)
    (fun i => (hq i).1) (fun i => (hq i).2)
  refine (div_le_div_of_nonneg_right h12 hn'.le).trans (le_trans ?_ hh)
  simp only [switchTriple, mul_assoc, ← Finset.mul_sum]
  exact le_of_eq (by ring)

def swLength (n : ℕ) := scaleRegion n (Q1Region (swSystem.Tblock n))

lemma sw_ceiling (ssa : StrongSubadditivity) (conc : ConditionalConcavity)
    (h : SwitchData) {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ swLength n, x.1 ≤ q1n b3 n := by
  let c := q1n b3 n * n
  have hcv : Convex ℝ {x : ℝ × ℝ | x.1 ≤ c} := by
    intro x hx y hy a b ha hb hab
    change a * x.1 + b * y.1 ≤ c
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans (by rw [← add_mul,hab,one_mul])
  have hsub : Q1Region (swSystem.Tblock n) ⊆ {x : ℝ × ℝ | x.1 ≤ c} := by
    refine closure_minimal (convexHull_min (Set.iUnion₂_subset fun τ ht => ?_) hcv)
      (isClosed_le continuous_fst continuous_const)
    obtain ⟨p,q,hp,hq,hw⟩ := sw_dom ssa conc h n τ ht
    rintro x ⟨_,hx,h1,_,h12⟩
    apply sw_upper hn p q hp hq
    · simpa only [Prod.fst_sum] using h1.trans hw.1
    · simpa only [Prod.snd_sum] using
        (le_add_of_nonneg_right hx).trans (h12.trans hw.2.2)
  rintro _ ⟨x,hx,rfl⟩
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr (hsub hx)

lemma sw_tensor (h : SwitchData) {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, switchTriple b3 (p i) (p i)) ∈ swSystem.Tblock n := by
  let x := fun i => twoLaw (p i) (hp i)
  let a := fun i => prepared (sectorAmp sector1) (x i)
  let b := fun i => prepared (sectorAmp sector2) (x i)
  have ha (i) : a i ∈ densities (Fin 3) :=
    average_density _ _ (h.left.asDesign sw_off_left).letter_density
  have hb (i) : b i ∈ densities (Fin 5) :=
    average_density _ _ (h.right.asDesign sw_off_right).letter_density
  refine ⟨⟨tensor a,tensor_density a ha⟩,⟨tensor b,tensor_density b hb⟩,?_⟩
  change _ = matrixTriple (jointPowers (Fin n) switchV) (tensor a) (tensor b)
  rw [matrixTriple_add _ sw_isometry a b ha hb]
  exact Finset.sum_congr rfl fun i _ => (sw_triple h.matrices (x i) (x i)).symm

theorem sw_intercept (ssa : StrongSubadditivity) (conc : ConditionalConcavity)
    (h : SwitchData) {n : ℕ} (hn : 0 < n) :
    IsGreatest {r : ℝ | (r,0) ∈ swLength n} (q1n b3 n) ∧ q1n b3 n < q1Star b3 := by
  obtain ⟨_,_,hmem,_,_,hlt⟩ := switch35_closed_form_and_non_truncation b3_gt_one hn
    (n_q1Star_not_nat n hn)
  refine ⟨⟨?_,fun r hr => sw_ceiling ssa conc h hn (r,0) hr⟩,hlt⟩
  obtain ⟨p,hp,h1,h12⟩ := switch35_schedule b3_gt_one hn (n_q1Star_not_nat n hn)
  let τ := ∑ i, switchTriple b3 (p i) (p i)
  have hsub : pentagon τ ⊆ Q1Region (swSystem.Tblock n) :=
    fun z hz => subset_closure (subset_convexHull ℝ _
      (Set.mem_iUnion₂.mpr ⟨τ,sw_tensor h p hp,hz⟩))
  have hh : (q1n b3 n,0) ∈ scaleRegion n (pentagon τ) := by
    rw [scaleRegion_pentagon hn]
    refine ⟨hmem.1,le_rfl,?_,?_,?_⟩
    · simpa only [τ,Prod.fst_sum] using h1.ge
    · dsimp only [τ]
      rw [Prod.snd_sum,Prod.fst_sum]
      refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (Nat.cast_nonneg n)
      have hb : 0 < b3 := by linarith [b3_gt_one]
      exact add_nonneg (mul_self_nonneg _) (mul_nonneg
        (mul_nonneg hb.le (sub_nonneg.mpr (hp i).2)) (sub_nonneg.mpr (hp i).2))
    · simpa only [τ,Prod.snd_sum,add_zero] using h12.ge
  exact Set.image_mono hsub hh

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel
