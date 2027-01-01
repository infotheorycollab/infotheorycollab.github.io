import Mathlib.LinearAlgebra.Vandermonde
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks

/-! Rank-one reversed Hankel section in Theorem 6(a). Here r is the blocklength,
and the public functional selects coefficient r-1 of an evaluation polynomial. -/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
open VLSAInstance
open scoped Matrix BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem thm_hankel_section {K M r : ℕ} (inst : VLSAInstance F M 1 K)
    (hr : 2 ≤ r) (hK : 0 < K) (t : Fin K → F)
    (hF : ∀ n : ℕ, n ≤ 2*r-2 → inst.F.mulVec (fun k => t k ^ n) = 0)
    (hG : ∀ n : ℕ, n ≤ 2*r-2 → inst.G.mulVec (fun k => t k ^ n) 0 =
      if n = r-1 then 1 else 0) :
    (fun _ => 1 / (r : ℝ)) ∈ inst.R_lin_single r ∧ R_Z_lin_star inst ≤ 1 / (r : ℝ) := by
  let w (k : Fin K) (j : Fin r) := t k ^ (r - 1 - j.val)
  let v (k : Fin K) (i : Fin r) := t k ^ i.val
  let z (u : Matrix (Fin 1) (Fin r) F) (k : Fin K) (i : Fin r) :=
    v k i * dotProduct (w k) (u 0)
  have decomp (u : Matrix (Fin 1) (Fin r) F) (i : Fin r) :
      (fun k => z u k i) = ∑ j : Fin r, u 0 j • (fun k => t k ^ (i.val + (r-1-j.val))) := by
    ext k
    simp only [z,v,w,dotProduct, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul,pow_add]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let s : DetSection inst r :=
    { hL := by omega
      toFun := fun u => Matrix.of (z u)
      ker_F := by
        intro u; ext l i
        change (inst.F.mulVecLin (fun k => z u k i)) l = 0
        rw [decomp,map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, Matrix.mulVecLin_apply, hF _ (by omega), smul_zero]
        rfl
      sec_G := by
        intro u; ext l i; fin_cases l
        change (inst.G.mulVecLin (fun k => z u k i)) 0 = u 0 i
        rw [decomp,map_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · rw [map_smul, Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul, hG _ (by omega),
              ite_eq_left (by omega), mul_one]
        · intro j _ hj
          rw [map_smul, Matrix.mulVecLin_apply, Pi.smul_apply, smul_eq_mul, hG _ (by omega),
              ite_eq_right (by omega), mul_zero]
        · simp }
  have hlin : s.IsLinear := by
    constructor
    · intro u₁ u₂; ext k i
      change v k i * dotProduct (w k) (u₁ 0 + u₂ 0) = z u₁ k i + z u₂ k i
      rw [dotProduct_add,mul_add]
    · intro c u; ext k i
      change v k i * dotProduct (w k) (c • u 0) = c * z u k i
      rw [dotProduct_smul, smul_eq_mul]; unfold z; ring
  have hm : (fun _ => 1 / (r : ℝ)) ∈ inst.R_lin_single r := by
    refine ⟨s.coordEntropyVec, ⟨s,hlin,rfl⟩, fun k => ?_⟩
    let ψ (u : Matrix (Fin 1) (Fin r) F) := dotProduct (w k) (u 0)
    let φ (x : F) (i : Fin r) := v k i * x
    have hh : Hq (Fintype.card F) (ProbDist.uniform (α := Matrix (Fin 1) (Fin r) F))
        (φ ∘ ψ) ≤ 1 :=
      (div_le_one (log2_pos_of_two_le Fintype.one_lt_card)).mpr
        ((H2_map_le _ ψ φ).trans (H2_le_log2_card _ ψ))
    exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
  have hb : BddBelow {x : ℝ | (fun _ => x) ∈ inst.R_lin} :=
    ⟨0, fun x hx => (prop_foundations_b inst (R_lin_subset_R_ind inst hx)).1 ⟨0,hK⟩⟩
  exact ⟨hm, csInf_le hb (subset_closure (Set.mem_iUnion.mpr ⟨r,hm⟩))⟩

/-- A monic matrix polynomial of degree d has total geometric multiplicity at most
dL at distinct field points. Its first d moments determine a family of kernel
vectors, since all later moments satisfy a common linear recurrence. -/
theorem moment_bound {d L K : ℕ} (t : Fin K → F) (ht : Function.Injective t)
    (A : Fin d → Matrix (Fin L) (Fin L) F) :
    ∑ k, (L - (squarePencil (t k ^ d) (fun j => t k ^ j.val) A).rank) ≤ d * L := by
  let B (k : Fin K) := squarePencil (t k ^ d) (fun j => t k ^ j.val) A
  let V (k : Fin K) := LinearMap.ker (B k).mulVecLin
  let Φ : (∀ k, V k) →ₗ[F] (Fin d → Fin L → F) :=
    { toFun := fun v j => ∑ k, t k ^ j.val • (v k).val
      map_add' := by intros; ext j i; simp [Finset.sum_add_distrib]
      map_smul' := by
        intro a v; ext j i
        simp [Finset.mul_sum, mul_left_comm] }
  have hi : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let m (n : ℕ) : Fin L → F := ∑ k, t k ^ n • (v k).val
    have recEq (b : ℕ) :
        m (b+d) + ∑ j : Fin d, (A j).mulVecLin (m (b+j.val)) = 0 := by
      dsimp only [m]
      simp_rw [map_sum, map_smul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d))), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz : (B k).mulVec (v k).val = 0 := (v k).property
      have hs := congrArg (fun x : Fin L → F => t k ^ b • x) hz
      simpa only [B, squarePencil, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.sum_mulVec, smul_add, Finset.smul_sum,
        smul_smul, smul_zero, pow_add, Matrix.mulVecLin_apply] using hs
    have van (n : ℕ) : m n = 0 := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n < d
        · exact congrFun (show Φ v = 0 from hv) ⟨n,hn⟩
        have hs : (∑ j : Fin d, (A j).mulVecLin (m (n-d+j.val))) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [ih _ (by omega), map_zero]
        have he := recEq (n-d)
        rwa [Nat.sub_add_cancel (le_of_not_gt hn),hs,add_zero] at he
    ext k i
    have hz : (fun k => (v k).val i) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht
      intro j
      simpa [m, Finset.sum_apply, mul_comm] using congrFun (van j.val) i
    exact congrFun hz k
  have hdim (k : Fin K) : Module.finrank F (V k) = L - (B k).rank := by
    have h : (B k).rank + Module.finrank F (V k) = L := by
      simpa [V, Matrix.rank] using (B k).mulVecLin.finrank_range_add_finrank_ker
    omega
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hle
  simpa only [hdim, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using hle


def uniformRegion (K d : ℕ) : Set (Fin K → ℝ) :=
  {R | (∀ i, 0 ≤ R i) ∧ ∑ i, max 0 (1 - R i) ≤ (d : ℝ)}

lemma uniformRegion_sub_bin {M K d : ℕ} (inst : VLSAInstance F M 1 K)
    (hd : d < K)
    (hvalid : ∀ I : Finset (Fin K), I.card = K-d → inst.rho I = 1) :
    uniformRegion K d ⊆ inst.P_bin := by
  classical
  intro R hR
  by_contra hnot
  obtain ⟨hP_closed, hP_conv⟩ := P_bin_isClosed_and_convex inst
  obtain ⟨f, u, hf_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hP_conv hP_closed hnot
  let c : Fin K → ℝ := fun k => f (Pi.single k 1)
  have hf_eq : ∀ x : Fin K → ℝ, f x = ∑ k : Fin K, c k * x k := by
    intro x
    have hx : x = ∑ k : Fin K, x k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have huniv_in : VLSAInstance.indicatorVec (Finset.univ : Finset (Fin K)) ∈ inst.P_bin :=
    ⟨VLSAInstance.indicatorVec Finset.univ, subset_convexHull ℝ _ ⟨Finset.univ, (rho_univ_eq_N inst), rfl⟩, fun _ => le_rfl⟩
  have hc_nonpos : ∀ k : Fin K, c k ≤ 0 := by
    intro k; by_contra hpos; push Not at hpos
    let t : ℝ := (u - f (VLSAInstance.indicatorVec Finset.univ)) / c k + 1
    have ht_nonneg : 0 ≤ t := by
      linarith [div_pos (sub_pos.mpr (hf_lt _ huniv_in)) hpos]
    have hmem : VLSAInstance.indicatorVec Finset.univ + t • Pi.single k (1 : ℝ) ∈ inst.P_bin := by
      obtain ⟨y, hy, hy_le⟩ := huniv_in
      refine ⟨y, hy, fun j => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, mul_one]; linarith [hy_le j]
      · simp only [ite_eq_right hjk, mul_zero, add_zero]; exact hy_le j
    have hlt := hf_lt _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hlt
    have hval : f (VLSAInstance.indicatorVec Finset.univ) + t * c k = u + c k := by
      have hne : f (Pi.single k 1) ≠ 0 := ne_of_gt hpos
      dsimp only [t, c]; field_simp [hne]; ring
    linarith
  let w : Fin K → ℝ := fun k => -c k
  have hw_nonneg : ∀ k : Fin K, 0 ≤ w k := fun k => neg_nonneg.mpr (hc_nonpos k)
  have hsep : ∀ y ∈ inst.P_bin, ∑ k : Fin K, w k * R k < ∑ k : Fin K, w k * y k := by
    intro y hy
    have hlt : f y < f R := lt_trans (hf_lt y hy) hu_lt
    rw [hf_eq y, hf_eq R] at hlt
    have h1 : ∑ k : Fin K, w k * R k = -(∑ k : Fin K, c k * R k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [w]; ring
    have h2 : ∑ k : Fin K, w k * y k = -(∑ k : Fin K, c k * y k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [w]; ring
    linarith
  let π : Equiv.Perm (Fin K) := Tuple.sort w
  have hπ_mono : Monotone (w ∘ π) := Tuple.monotone_sort w
  let e : Fin (K-d) → Fin K := fun i => π ⟨i.val,by omega⟩
  let I := Finset.univ.image e
  have hI : I.card = K-d := by
    have he : Function.Injective e := by
      intro i j hij
      exact Fin.ext (congrArg (fun z : Fin K => z.val) (π.injective hij))
    simp [I,Finset.card_image_of_injective _ he]
  let q : Fin K := ⟨K-d-1,by omega⟩
  let C := w (π q)
  have hC : 0 ≤ C := hw_nonneg _
  let x (k : Fin K) := 1 - max 0 (1-R k)
  have hx (k : Fin K) : 0 ≤ x k ∧ x k ≤ 1 ∧ x k ≤ R k := by
    unfold x
    have := hR.1 k
    simp only [max_def]; split <;> refine ⟨?_,?_,?_⟩ <;> linarith
  have hpoint (k : Fin K) :
      w k * indicatorVec I k - w k * R k ≤ C * (indicatorVec I k - x k) := by
    have hxk := hx k
    have hle := mul_le_mul_of_nonneg_left hxk.2.2 (hw_nonneg k)
    by_cases hk : k ∈ I
    · have hsmall : w k ≤ C := by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
        exact hπ_mono (show (⟨i.val,by omega⟩ : Fin K) ≤ q by
          apply Fin.le_def.mpr; dsimp [q]; omega)
      simp only [indicatorVec, hk, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hxk.2.1)]
    · have hlarge : C ≤ w k := by
        have hval : K-d ≤ (π.symm k).val := by
          by_contra! hn
          exact hk (Finset.mem_image.mpr ⟨⟨_,hn⟩,Finset.mem_univ _,π.apply_symm_apply k⟩)
        have he := hπ_mono (show q ≤ π.symm k by apply Fin.le_def.mpr; dsimp [q]; omega)
        simpa [Function.comp_def,C] using he
      simp only [indicatorVec, hk, ↓reduceIte]
      nlinarith [mul_le_mul_of_nonneg_right hlarge hxk.1]
  have hsum : ∑ k, indicatorVec I k ≤ ∑ k, x k := by
    have : ∑ k, indicatorVec I k = (I.card : ℝ) := by simp [indicatorVec]
    rw [this,hI,Nat.cast_sub hd.le]
    simp only [x,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact sub_le_sub_left hR.2 _
  have hres := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpoint k)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hres
  exact (not_le_of_gt (hsep (indicatorVec I)
    ⟨_, subset_convexHull ℝ _ ⟨I,hvalid I hI,rfl⟩,fun _ => le_rfl⟩))
      (sub_nonpos.mp (hres.trans (mul_nonpos_of_nonneg_of_nonpos hC (sub_nonpos.mpr hsum))))


lemma uniform_symmetric {M K d : ℕ} (inst : VLSAInstance F M 1 K) (hd : d < K)
    (he : inst.R_lin = uniformRegion K d) :
    R_Z_lin_star inst = 1 - (d : ℝ)/K := by
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hdk : (d:ℝ) ≤ K := by exact_mod_cast hd.le
  have hu : (fun _ => 1 - (d:ℝ)/K) ∈ inst.R_lin := by
    rw [he]
    constructor
    · intro i; exact sub_nonneg.mpr ((div_le_one hk).mpr hdk)
    · simp only [sub_sub_cancel, max_eq_right (div_nonneg (Nat.cast_nonneg d) hk.le),
        Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact le_of_eq (mul_div_cancel₀ _ hk.ne')
  have hl (x : ℝ) (hx : (fun _ => x) ∈ inst.R_lin) : 1 - (d:ℝ)/K ≤ x := by
    rw [he] at hx
    have h := hx.2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul] at h
    have hle : 1-x ≤ (d:ℝ)/K := by
      rw [le_div_iff₀ hk,mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hk.le).trans h
    linarith
  exact le_antisymm (csInf_le ⟨1 - (d:ℝ)/K, fun x hx => hl x hx⟩ hu)
    (le_csInf ⟨_,hu⟩ fun x hx => hl x hx)

/-- Rows are arbitrary nonzero multiples of (t^d,1,t,...,t^(d-1)).
This is the affine chart of the rational normal curve complementary to p₀,
after reversing the order of the d auxiliary coordinates. -/
theorem thm_rnc {M K d : ℕ} (inst : VLSAInstance F M 1 K)
    (H : AdaptedBasis inst d) (hd : d < K)
    (t c : Fin K → F) (ht : Function.Injective t) (hc : ∀ k, c k ≠ 0)
    (h1 : ∀ k, H.H1 k 0 = c k * t k ^ d)
    (h2 : ∀ k j, H.H2 k j = c k * t k ^ j.val) :
    inst.R_lin = inst.P_bin ∧ inst.P_bin = uniformRegion K d ∧
    R_Z_lin_star inst = 1 - (d:ℝ)/K := by
  classical
  have hvalid : ∀ I : Finset (Fin K), I.card = K-d → inst.rho I = 1 := by
    intro I hI
    have hcard : Fintype.card (↥(Iᶜ : Finset (Fin K))) = d := by
      rw [Fintype.card_coe, Finset.card_compl,Fintype.card_fin]; omega
    let e := Fintype.equivFinOfCardEq hcard
    let z (i : Fin d) := t (e.symm i).val
    have hz : Function.Injective z := by
      intro i j hij; exact e.symm.injective (Subtype.ext (ht hij))
    let W := Matrix.vandermonde z
    let y (i : Fin d) := -(z i ^ d)
    let v := W⁻¹.mulVec y
    have hv : W.mulVec v = y := by
      dsimp [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
        (Matrix.det_vandermonde_ne_zero_iff.mpr hz)), Matrix.one_mulVec]
    let V : Matrix (Fin d) (Fin 1) F := Matrix.of fun j _ => v j
    refine rho_eq_N_of_supported_right_inv inst I (H.H1 + H.H2 * V) ?_ ?_ ?_
    · rw [Matrix.mul_add,← Matrix.mul_assoc,H.FH1,H.FH2,Matrix.zero_mul,add_zero]
    · rw [Matrix.mul_add,← Matrix.mul_assoc,H.GH1,H.GH2,Matrix.zero_mul,add_zero]
    · intro k hk i; rw [Subsingleton.elim i (0 : Fin 1)]
      let u : (Iᶜ : Finset (Fin K)) := ⟨k,Finset.mem_compl.mpr hk⟩
      have he : z (e u) = t k := by simp [z,u]
      have hsum : (∑ j : Fin d, t k ^ j.val * v j) = -(t k ^ d) := by
        simpa [W,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,y,he] using congrFun hv (e u)
      simp only [Matrix.add_apply,Matrix.mul_apply,V,Matrix.of_apply,h1,h2,
        mul_assoc, ← Finset.mul_sum,hsum,mul_neg,add_neg_cancel]
  have hp := uniformRegion_sub_bin inst hd hvalid
  have hlin : inst.R_lin ⊆ uniformRegion K d := by
    rw [prop_foundations_d_pencil inst H]
    have hclosed : IsClosed (uniformRegion K d) := by
      have hcont : Continuous (fun R : Fin K → ℝ => ∑ k, max 0 (1-R k)) :=
        continuous_finsetSum _ fun k _ => continuous_const.max (continuous_const.sub (continuous_apply k))
      unfold uniformRegion
      simp only [Set.ofPred_and,Set.ofPred_forall]
      exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
        (isClosed_le hcont continuous_const)
    refine closure_minimal ?_ hclosed
    rintro R ⟨x,⟨L,hL,A,hx⟩,hle⟩
    let B (j : Fin d) := (A j).submatrix id (fun i => (0,i))
    let P (k : Fin K) := squarePencil (t k ^ d) (fun j => t k ^ j.val) B
    have hr (k : Fin K) : (P k).rank ≤ (pencilMatrix (H.H1 k) (H.H2 k) A).rank := by
      have he : (pencilMatrix (H.H1 k) (H.H2 k) A).submatrix id (fun i => (0,i)) =
          c k • P k := by
        ext i j
        simp only [P,B,squarePencil,pencilMatrix,Matrix.submatrix_apply,Matrix.of_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply,
          smul_eq_mul, id_eq,h1,h2,mul_add,Finset.mul_sum, mul_assoc]
        split <;> simp
      rw [← Matrix.rank_smul_of_mem_nonZeroDivisors (P k) (mem_nonZeroDivisors_of_ne_zero (hc k)),← he]
      exact Matrix.rank_submatrix_le _ _ _
    have hl : (0:ℝ) < L := by exact_mod_cast hL
    constructor
    · intro k
      refine le_trans ?_ (hle k)
      rw [hx]; positivity
    · have hb : ∑ k, (L - (P k).rank) ≤ d*L := moment_bound t ht B
      have hreal : ∑ k, ((L - (P k).rank : ℕ):ℝ) ≤ (d:ℝ)*L := by exact_mod_cast hb
      calc
        _ ≤ ∑ k, ((L - (P k).rank : ℕ):ℝ) / (L:ℝ) := by
          refine Finset.sum_le_sum fun k _ => max_le (by positivity) ?_
          have hu : (P k).rank ≤ L := (Matrix.rank_le_height _).trans (by simp)
          rw [Nat.cast_sub hu,sub_div,div_self hl.ne']
          apply sub_le_sub_left
          refine le_trans ?_ (hle k)
          rw [hx]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hr k) hl.le
        _ ≤ (d:ℝ) := by rw [← Finset.sum_div,div_le_iff₀ hl]; exact hreal
  have hb := P_bin_sub_R_lin inst
  exact ⟨Set.Subset.antisymm (hlin.trans hp) hb,Set.Subset.antisymm (hb.trans hlin) hp,
    uniform_symmetric inst hd (Set.Subset.antisymm hlin (hp.trans hb))⟩

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
