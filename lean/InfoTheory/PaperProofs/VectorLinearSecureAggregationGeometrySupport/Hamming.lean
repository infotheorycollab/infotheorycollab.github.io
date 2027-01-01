import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZ
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Hamming
open VLSAInstance InfoTheory.Bridge
open scoped BigOperators Matrix
set_option maxHeartbeats 2000000
noncomputable section
abbrev V := Fin 3 → ZMod 2

def b : Fin 7 → V :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1],![1,1,1]]

lemma sum_b (f : V → ℝ) : ∑ i, f (b i) = ∑ v ∈ Finset.univ.erase 0, f v := by
  refine Finset.sum_bij (fun i _ => b i) ?_ ?_ ?_ (by intros;rfl)
  · intro i _;exact Finset.mem_erase.mpr ⟨(by decide : ∀ j,b j ≠ 0) i,Finset.mem_univ _⟩
  · exact fun i _ j _ h => (by decide : ∀ i j,b i=b j → i=j) _ _ h
  intro v hv
  have he : ![v 0,v 1,v 2] = v := by ext i;fin_cases i <;> rfl
  have h := (by decide : ∀ a c d : ZMod 2, ![a,c,d] ≠ 0 → ∃ i,b i = ![a,c,d])
    (v 0) (v 1) (v 2) (by rw [he];exact (Finset.mem_erase.mp hv).1)
  obtain ⟨i,hi⟩ := h
  exact ⟨i,Finset.mem_univ _,hi.trans he⟩

variable (I : VLSAInstance (ZMod 2) 3 1 7)
  (hf : ∀ i j, I.F i j = b j i) (hg : ∀ j,I.G 0 j = 1)

include hf hg in
lemma section_form (c : Fin 7 → ZMod 2) (u : ZMod 2) (h : I.F.mulVec c = 0)
    (hu : I.G.mulVec c 0 = u) :
    ∀ i,c i = u + ∑ j,b i j * (c (j.castAdd 4) - u) := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have hz (v : ZMod 2) : 2*v=0 := by rw [show (2:ZMod 2)=0 by decide,zero_mul]
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hf,hg,b] at h0 h1 h2 hu
  intro i;fin_cases i <;> simp [Fin.sum_univ_succ,b]
  · linear_combination h2 - hu + hz (c 3)
  · linear_combination h1 - hu + hz (c 4)
  · linear_combination h0 - hu + hz (c 5)
  · linear_combination h0+h1+h2-2*hu

include hf hg in
lemma section_bound {L : ℕ} (s : DetSection I L) (k : Fin 7) :
    3 ≤ s.coordEntropyVec k + ∑ i,s.coordEntropyVec i := by
  let e : Matrix (Fin 1) (Fin L) (ZMod 2) ≃ (Fin L → ZMod 2) :=
    { toFun := fun v => v 0
      invFun := fun u => Matrix.of fun _ => u
      left_inv := fun v => by ext i j;rw [Subsingleton.elim i 0];rfl
      right_inv := fun _ => rfl }
  have hd : ProbDist.map e ProbDist.uniform = ProbDist.uniform := by
    apply probDist_ext
    intro u
    simp only [ProbDist.map,ProbDist.uniform]
    rw [Finset.sum_eq_single (e.symm u)]
    · simp [Fintype.card_congr e]
    · intro v _ hn; simp [show e v ≠ u from fun h => hn (e.eq_symm_apply.mpr h)]
    · simp
  let f (u : Fin L → ZMod 2) (j : Fin 3) (l : Fin L) :=
    s.toFun (e.symm u) (j.castAdd 4) l - u l
  let S (v : V) (u : Fin L → ZMod 2) (l : Fin L) := u l + ∑ j,v j * f u j l
  let h (v : V) := H2 ProbDist.uniform (S v)
  have he (i) : s.coordEntropyVec i = h (b i) / (L:ℝ) := by
    have hs : (fun u => s.toFun u i) = S (b i) ∘ e := by
      ext u l
      have hF : I.F.mulVec (fun k => s.toFun u k l) = 0 :=
        funext fun j => congrFun (congrFun (s.ker_F u) j) l
      have hG : I.G.mulVec (fun k => s.toFun u k l) 0 = u 0 l := congrFun (congrFun (s.sec_G u) 0) l
      simp only [Function.comp_apply,S,f,e.symm_apply_apply]
      exact section_form I hf hg _ _ hF hG i
    have ht : log2 2 = 1 := by unfold log2;exact div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
    unfold DetSection.coordEntropyVec Hq h H2
    rw [hs,← map_comp_eq,hd,ZMod.card,Nat.cast_ofNat,ht,div_one]
  have hu : 2*h (b k) + ∑ v ∈ (Finset.univ.erase (0:V)).erase (b k), h v ≥ 3*(L:ℝ) :=
    (thm_binary_msz_c_shannon_section s.hL f).1 _ ((by decide : ∀ j,b j ≠ 0) k)
  simp_rw [he]
  rw [← Finset.sum_div,sum_b h,← add_div,le_div_iff₀ (Nat.cast_pos.mpr s.hL),
    ← Finset.add_sum_erase _ h (Finset.mem_erase.mpr ⟨(by decide : ∀ j,b j ≠ 0) k,Finset.mem_univ _⟩)]
  linarith

def word (l i : Fin 7) := 1 + dotProduct (b i) (b l)

include hf hg in
lemma avoid (A : Finset (Fin 7)) (h : A.card ≤ 2) : I.rho Aᶜ = 1 := by
  obtain ⟨B,hB,_,hc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) h (by decide)
  obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp hc
  obtain ⟨l,hi,hj⟩ := (by decide : ∀ i j, ∃ l,word l i = 0 ∧ word l j = 0) i j
  refine rho_eq_N_of_supported_right_inv I Aᶜ (Matrix.of fun k _ => word l k) ?_ ?_ ?_
  · ext u v
    simp only [Matrix.mul_apply,hf,Matrix.of_apply,Matrix.zero_apply]
    exact (by decide : ∀ u l, ∑ k,b k u * word l k = 0) u l
  · ext u v;rw [Subsingleton.elim u 0,Subsingleton.elim v 0]
    simp only [Matrix.mul_apply,hg,Matrix.of_apply,one_mul,Matrix.one_apply_eq]
    exact (by decide : ∀ l,∑ k,word l k = 1) l
  · intro k hk _
    have ht := hB (by simpa using hk : k ∈ A)
    simp at ht
    rcases ht with rfl|rfl <;> assumption

include hf hg in
theorem cut : I.R_Z_cut_star = 1/3 := by
  have hu : (fun _ => (1:ℝ)/3) ∈ I.P_cut := by
    refine ⟨fun _ => by norm_num,fun A => ?_⟩
    rw [Finset.sum_const,nsmul_eq_mul]
    by_cases h : A.card ≤ 2
    · rw [avoid I hf hg A h];norm_num
    have : (3:ℝ) ≤ A.card := by exact_mod_cast (show 3 ≤ A.card by omega)
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) (I.rho Aᶜ)]
  let A : Finset (Fin 7) := {0,1,3}
  have hl : I.rho Aᶜ = 0 := by
    by_contra h
    have h1 := rho_le_N I Aᶜ
    obtain ⟨c,hF,hG,hc⟩ := exists_codeword_supp_subset_of_rho_eq_one I Aᶜ (by omega)
    have hz (k) (hk : k ∈ A) : c k = 0 := by
      by_contra h;exact Finset.mem_compl.mp (hc k h) hk
    have hh := section_form I hf hg c 1 hF hG 3
    simp [b,Fin.sum_univ_succ,hz 0 (by decide),hz 1 (by decide),hz 3 (by decide)] at hh
    exact (by decide : ¬ ((0 : ZMod 2) = 1 + (1 + 1))) hh
  refine le_antisymm (csInf_le ⟨0,fun _ hr => hr.1 0⟩ hu) (le_csInf ⟨_,hu⟩ ?_)
  intro r hr
  have ht := hr.2 A
  rw [hl,Finset.sum_const,show A.card=3 by decide,nsmul_eq_mul] at ht
  push_cast at ht;linarith

include hf hg in
theorem unrestricted :
    (∀ R ∈ I.R_ind, (∀ i,3 ≤ R i + ∑ j,R j) ∧ 21/8 ≤ ∑ j,R j) ∧
    3/8 ≤ I.R_Z_star ∧ I.R_Z_cut_star = 1/3 := by
  have hb (R : Fin 7 → ℝ) (hr : R ∈ I.R_ind) (k : Fin 7) : 3 ≤ R k + ∑ i,R i := by
    have hc : IsClosed {R : Fin 7 → ℝ | 3 ≤ R k + ∑ i,R i} := by
      apply isClosed_le <;> fun_prop
    rw [prop_foundations_a_ind] at hr
    obtain ⟨v,hv,h⟩ := hr
    have ht : 3 ≤ v k + ∑ i,v i := closure_minimal (show I.H_set ⊆ {R | 3 ≤ R k + ∑ i,R i} from
      by rintro _ ⟨L,s,rfl⟩;exact section_bound I hf hg s k) hc hv
    exact ht.trans (add_le_add (h k) (Finset.sum_le_sum fun i _ => h i))
  refine ⟨fun R hr => ⟨hb R hr,?_⟩,le_csInf ?_ ?_,cut I hf hg⟩
  · have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb R hr i)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at hu
    push_cast at hu;linarith
  · have h := avoid I hf hg ∅ (by simp)
    rw [Finset.compl_empty] at h
    exact ⟨1,R_lin_subset_R_ind I (P_bin_sub_R_lin I
      ⟨indicatorVec Finset.univ,subset_convexHull ℝ _ ⟨_,h,rfl⟩,fun i => by simp [indicatorVec]⟩)⟩
  intro r hr
  have ht := hb (fun _ => r) hr 0
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  push_cast at ht;linarith
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Hamming
