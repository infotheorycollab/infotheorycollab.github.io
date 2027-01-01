import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Hankel
import InfoTheory.Bridge.FeketeAndCopyLemma

/-! Kakeya sets and individual key rates (Theorem 7(c)).
The fixed-length transfer in Proposition 1 eliminates the need for another
typical-set argument. Common line parameters across Cartesian blocks cost
only one factor of the field size, independently of the number of blocks. -/

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Kakeya
open VLSAInstance InfoTheory.Bridge
open scoped BigOperators Matrix

set_option maxHeartbeats 1200000
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def HasLines {n : ℕ} (E : Finset (Fin n → F)) : Prop :=
  ∀ u : Fin n → F, ∃ b : Fin n → F, ∀ a : F, b + a • u ∈ E

variable (F) in
noncomputable def size (n : ℕ) :=
  sInf {x : ℕ | ∃ E : Finset (Fin n → F), HasLines E ∧ x = E.card}

lemma size_le {n : ℕ} {E : Finset (Fin n → F)} (h : HasLines E) : size F n ≤ E.card :=
  Nat.sInf_le ⟨E,h,rfl⟩

lemma optimal (n : ℕ) : ∃ E : Finset (Fin n → F), HasLines E ∧ size F n = E.card := by
  have hn : {x : ℕ | ∃ E : Finset (Fin n → F), HasLines E ∧ x = E.card}.Nonempty :=
    ⟨_, Finset.univ, fun _ => ⟨0,fun _ => Finset.mem_univ _⟩,rfl⟩
  exact Nat.sInf_mem hn

lemma size_pos (n : ℕ) : 0 < size F n := by
  obtain ⟨E,hE,he⟩ := optimal (F := F) n
  obtain ⟨b,hb⟩ := hE 0
  rw [he]
  exact Finset.card_pos.mpr ⟨_,hb 0⟩

lemma product (m n : ℕ) : size F (m+n) ≤ size F m * size F n := by
  obtain ⟨E,hE,he⟩ := optimal (F := F) m
  obtain ⟨D,hD,hd⟩ := optimal (F := F) n
  let U := (E ×ˢ D).image fun p => Fin.append p.1 p.2
  have hu : HasLines U := by
    intro u
    obtain ⟨b,hb⟩ := hE (fun i => u (Fin.castAdd n i))
    obtain ⟨c,hc⟩ := hD (fun i => u (Fin.natAdd m i))
    refine ⟨Fin.append b c, fun t => Finset.mem_image.mpr ⟨(b + t • (fun i => u (Fin.castAdd n i)),c + t • (fun i => u (Fin.natAdd m i))),
      Finset.mem_product.mpr ⟨hb t,hc t⟩,?_⟩⟩
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [he,hd,← Finset.card_product]
  exact (size_le hu).trans Finset.card_image_le

variable (F) in
noncomputable def logSize (n : ℕ) : ℝ := log2 (size F n) / log2 (Fintype.card F)

variable (F) in
noncomputable def exponent : ℝ :=
  sInf {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = logSize F n / n}

lemma logSize_lower : ∃ c : ℝ, ∀ n : ℕ, 0 < n → c * (n : ℝ) ≤ logSize F n := by
  refine ⟨0,fun n _ => ?_⟩
  rw [zero_mul]
  exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast size_pos (F := F) n))
    (Real.log_pos (by norm_num)).le) (log2_pos_of_two_le Fintype.one_lt_card).le

lemma limit : Filter.Tendsto (fun n : ℕ => logSize F n / n) Filter.atTop (nhds (exponent F)) := by
  refine fekete_subadditive_tendsto (fun m n _ _ => ?_) logSize_lower
  have hp (k : ℕ) : (0 : ℝ) < size F k := by exact_mod_cast size_pos (F := F) k
  unfold logSize
  rw [← add_div,← log2_mul_pos (hp m) (hp n)]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.log_le_log (hp _) (by exact_mod_cast product (F := F) m n))
      (Real.log_pos (by norm_num)).le) (log2_pos_of_two_le Fintype.one_lt_card).le

variable {M K : ℕ} (inst : VLSAInstance F M 1 K) (H : AdaptedBasis inst 1)
    (e : Fin K ≃ F) (h1 : ∀ k, H.H1 k 0 = e k) (h2 : ∀ k, H.H2 k 0 = 1)

include h1 h2 in
lemma toSection {n : ℕ} (hn : 0 < n) {E : Finset (Fin n → F)} (hE : HasLines E) :
    ∃ s : DetSection inst n, ∀ k, s.coordEntropyVec k ≤
      log2 E.card / log2 (Fintype.card F) / n := by
  choose b hb using hE
  let s : DetSection inst n :=
    { hL := hn
      toFun := fun u => H.H1 * u + H.H2 * Matrix.of (fun _ => b (u 0))
      ker_F := by
        intro u
        rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,H.FH1,H.FH2]
        simp
      sec_G := by
        intro u
        rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,H.GH1,H.GH2]
        simp }
  refine ⟨s,fun k => div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (H2_map_le_log2_card_image _ _ E ?_ ⟨_,hb 0 0⟩)
    (log2_pos_of_two_le Fintype.one_lt_card).le) (Nat.cast_nonneg _)⟩
  intro u _
  have he : s.toFun u k = b (u 0) + e k • u 0 := by
    ext j; simp [s,Matrix.mul_apply,h1,h2,add_comm]
  rw [he]; exact hb _ _

include h1 h2 in
lemma section_lines {n : ℕ} (s : DetSection inst n) (u : Fin n → F) :
    ∃ b : Fin n → F, ∀ k, s.toFun (Matrix.of fun _ => u) k = b + e k • u := by
  let x : Matrix (Fin 1) (Fin n) F := Matrix.of fun _ => u
  have hcol (j : Fin n) : ∃ y : F, ∀ k, s.toFun x k j = y + e k * u j := by
    let c := fun k => s.toFun x k j
    have hf : inst.F.mulVec c = 0 := funext fun i => congrFun (congrFun (s.ker_F x) i) j
    obtain ⟨v,w,he⟩ := H.spans_kerF c hf
    have hg : inst.G.mulVec c 0 = u j := congrFun (congrFun (s.sec_G x) 0) j
    rw [he, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        H.GH1,H.GH2,Matrix.one_mulVec,Matrix.zero_mulVec,add_zero] at hg
    refine ⟨w 0,fun k => ?_⟩
    change c k = _
    rw [he]
    simp [Matrix.mulVec,dotProduct,h1,h2,hg,add_comm]
  choose b hb using hcol
  exact ⟨b,fun k => funext fun j => hb j k⟩

lemma coord_support {n : ℕ} (s : DetSection inst n) (k : Fin K) :
    ∃ B : Finset (Fin n → F), B.card = (sectionToScheme inst s).keySupportCard k ∧
    ∀ u, s.toFun u k ∈ B := by
  classical
  let P := ProbDist.uniform (α := Matrix (Fin 1) (Fin n) F)
  let B := Finset.univ.filter fun x => (P.map fun u => s.toFun u k).pmf x ≠ 0
  refine ⟨B,?_,fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  · have he : ((sectionToScheme inst s).keyDist.map fun z => z k) =
        P.map (fun u => s.toFun u k) := map_comp_eq P s.toFun (fun z => z k)
    unfold ValidVLSAScheme.keySupportCard
    rw [he]; rfl
  · apply ne_of_gt
    simp only [ProbDist.map]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨u,Finset.mem_univ _,?_⟩
    · split <;> [exact P.nonneg _; exact le_rfl]
    · simp [P,ProbDist.uniform,Fintype.card_pos]

include h1 h2 in
lemma block_power {n Z : ℕ} (s : DetSection inst n)
    (hz : ∀ k, (sectionToScheme inst s).keySupportCard k ≤ (Fintype.card F)^Z) (m : ℕ) :
    size F (m*n) ≤ (Fintype.card F)^(Z*m+1) := by
  classical
  choose B hB hmem using coord_support inst s
  let liftBlock (k : Fin K) (v : Fin m → ↥(B k)) (i : Fin (m*n)) : F :=
    (v (finProdFinEquiv.symm i).1).val (finProdFinEquiv.symm i).2
  let C (k : Fin K) := Finset.univ.image (liftBlock k)
  let E := Finset.univ.biUnion C
  have hE : HasLines E := by
    intro u
    let U (j : Fin m) (l : Fin n) := u (finProdFinEquiv (j,l))
    choose b hb using fun j => section_lines inst H e h1 h2 s (U j)
    let y (i : Fin (m*n)) := b (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    refine ⟨y,fun t => ?_⟩
    let k := e.symm t
    let v (j : Fin m) : ↥(B k) :=
      ⟨s.toFun (Matrix.of fun _ => U j) k, hmem k _⟩
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨v, Finset.mem_univ _, ?_⟩⟩
    ext i
    simp only [v,liftBlock,hb,k,y,U, Pi.add_apply,Pi.smul_apply,Equiv.apply_symm_apply,Prod.mk.eta]
  refine (size_le hE).trans ?_
  have hk : K = Fintype.card F := by simpa using Fintype.card_congr e
  calc
    E.card ≤ ∑ k, (C k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin K, ((Fintype.card F)^Z)^m := by
      refine Finset.sum_le_sum fun k _ => Finset.card_image_le.trans ?_
      rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hB]
      exact Nat.pow_le_pow_left (hz k) _
    _ = _ := by simp [hk,pow_mul,pow_succ,mul_comm]

include h1 h2 in
lemma exponent_le_fixed {n Z : ℕ} (s : DetSection inst n)
    (hz : ∀ k, (sectionToScheme inst s).keySupportCard k ≤ (Fintype.card F)^Z) :
    exponent F ≤ (Z : ℝ) / n := by
  have hn : 0 < n := s.hL
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnr]
  by_contra! hx
  have he : 0 < exponent F * n - Z := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (exponent F * n - Z))
  have hmp : 0 < m := by exact_mod_cast (div_pos one_pos he).trans hm
  have hmn := Nat.mul_pos hmp hn
  have hmnr : (0:ℝ) < ((m*n : ℕ) : ℝ) := by exact_mod_cast hmn
  have hle : exponent F * ((m*n : ℕ) : ℝ) ≤ logSize F (m*n) :=
    (le_div_iff₀ hmnr).mp (fekete_subadditive_inf_le logSize_lower hmn)
  have hcard := block_power inst H e h1 h2 s hz m
  have hlog : logSize F (m*n) ≤ ((Z*m+1 : ℕ) : ℝ) := by
    rw [logSize,div_le_iff₀ (log2_pos_of_two_le Fintype.one_lt_card)]
    have h := Real.log_le_log (Nat.cast_pos.mpr (size_pos (F := F) (m*n)))
      (show (size F (m*n) : ℝ) ≤ (Fintype.card F : ℝ)^(Z*m+1) by exact_mod_cast hcard)
    rw [Real.log_pow] at h
    unfold log2
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (Real.log_pos (by norm_num)).le
  have hfin := hle.trans hlog
  push_cast at hfin
  rw [div_lt_iff₀ he] at hm
  nlinarith

include h1 h2 in
lemma exponent_le_section {n : ℕ} (s : DetSection inst n) (r : ℝ)
    (hr : ∀ k, s.coordEntropyVec k ≤ r) : exponent F ≤ r := by
  by_contra! hx
  have he : 0 < (exponent F-r)/2 := by linarith
  obtain ⟨m,_,v,Z,hcard,hrate⟩ := detSection_asymptotic_fixed_length inst s he
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ Z ⟨e.symm 0,Finset.mem_univ _⟩
  have hu : ∀ i, (sectionToScheme inst v).keySupportCard i ≤ (Fintype.card F)^(Z k) :=
    fun i => (hcard i).trans (Nat.pow_le_pow_right Fintype.card_pos (hk i (Finset.mem_univ _)))
  linarith [exponent_le_fixed inst H e h1 h2 v hu,hrate k, hr k]

include h1 h2 in
theorem thm_kakeya :
    R_Z_lin_star inst = 1 - 1 / (Fintype.card F : ℝ) ∧
    R_Z_star inst = exponent F ∧
    Filter.Tendsto (fun n : ℕ => logSize F n / n) Filter.atTop (nhds (R_Z_star inst)) := by
  have hk : K = Fintype.card F := by simpa using Fintype.card_congr e
  have hk1 : 1 < K := hk.symm ▸ Fintype.one_lt_card
  have hlin := (thm_rnc inst H hk1 e (fun _ => 1) e.injective
    (fun _ => one_ne_zero) (fun k => by simp [h1]) (fun k j => by
      rw [Subsingleton.elim j (0 : Fin 1)]; simp [h2])).2.2
  have hm (n : ℕ) (hn : 0 < n) : (fun _ => logSize F n / n) ∈ inst.R_ind := by
    obtain ⟨E,hE,he⟩ := optimal (F := F) n
    obtain ⟨s,hs⟩ := toSection inst H e h1 h2 hn hE
    unfold logSize
    rw [prop_foundations_a_ind,he]
    exact ⟨s.coordEntropyVec, subset_closure ⟨n,s,rfl⟩,hs⟩
  have hb : BddBelow {x : ℝ | (fun _ => x) ∈ inst.R_ind} :=
    ⟨0,fun x hx => (prop_foundations_b inst hx).1 (e.symm 0)⟩
  have heq : R_Z_star inst = exponent F := by
    apply le_antisymm
    · refine le_csInf ⟨_,1,by decide,rfl⟩ ?_
      rintro x ⟨n,hn,rfl⟩
      exact csInf_le hb (hm n hn)
    · refine le_csInf ⟨_,hm 1 (by decide)⟩ ?_
      intro x hx
      change (fun _ => x) ∈ inst.R_ind at hx
      rw [prop_foundations_a_ind] at hx
      obtain ⟨v,hv,hvle⟩ := hx
      by_contra! hlt
      have he : 0 < (exponent F-x)/2 := by linarith
      obtain ⟨w,⟨n,s,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hv _ he
      rw [dist_pi_lt_iff he] at hd
      have hu : ∀ k, s.coordEntropyVec k ≤ x + (exponent F-x)/2 := by
        intro k
        have ht := hd k
        rw [Real.dist_eq] at ht
        linarith [(abs_lt.mp ht).1,hvle k]
      linarith [exponent_le_section inst H e h1 h2 s _ hu]
  refine ⟨by simpa [hk] using hlin,heq,?_⟩
  rw [heq]
  exact limit

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Kakeya
