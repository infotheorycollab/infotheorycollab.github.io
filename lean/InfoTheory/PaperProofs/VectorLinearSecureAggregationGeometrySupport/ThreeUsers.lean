import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.SumDiff
import Mathlib.FieldTheory.Finite.Basic

/-! Generic three-user instances, Theorem 7(a). -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
namespace ThreeUsers

open VLSAInstance
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [DecidableEq F] [Fintype F]
    (a : F) (h0 : a ≠ 0) (h1 : a ≠ 1)
local notation "J" => instK3 a h0 h1

def vertex (i : Fin 3) := indicatorVec ({i}ᶜ : Finset (Fin 3))

lemma pair (i : Fin 3) : vertex i ∈ (J).P_bin := by
  let c : Fin 3 → Fin 3 → F :=
    ![![0, -(a-1)⁻¹, (a-1)⁻¹], ![-a⁻¹, 0, a⁻¹], ![-1, 1, 0]]
  refine ⟨vertex i, subset_convexHull ℝ _ ⟨{i}ᶜ, ?_, rfl⟩, fun _ => le_rfl⟩
  refine rho_eq_N_of_supported_right_inv J _ (Matrix.of fun k _ => c i k) ?_ ?_ ?_
  · ext r j; fin_cases i <;> simp [instK3, c, Matrix.mul_apply, Fin.sum_univ_three]
  · ext r j; fin_cases r; fin_cases j; fin_cases i <;>
      simp [instK3, c, Matrix.mul_apply, Fin.sum_univ_three, h0]
    field_simp [sub_ne_zero.mpr h1]
    ring
  · intro k hk _
    simp at hk
    subst k
    fin_cases i <;> rfl

def cuts : Set (Fin 3 → ℝ) := {R | (∀ k, 0 ≤ R k) ∧
    1 ≤ R 0 + R 1 ∧ 1 ≤ R 0 + R 2 ∧ 1 ≤ R 1 + R 2}

lemma cut_necessary : (J).P_cut ⊆ cuts := by
  intro R hR
  have hs (i : Fin 3) : (J).rho {i} = 0 := by
    have hle := rho_le_N J {i}
    by_contra hn
    obtain ⟨c, hF, hG, hc⟩ := exists_codeword_supp_subset_of_rho_eq_one J {i} (by omega)
    have hzero (j : Fin 3) (hj : j ≠ i) : c j = 0 := by
      by_contra h
      exact hj (Finset.mem_singleton.mp (hc j h))
    have hsum := congrFun hF 0
    simp only [instK3, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single i (fun j _ hj => hzero j hj) (by simp)] at hsum
    have : c = 0 := funext fun j => by
      by_cases hj : j = i
      · subst j; exact hsum
      · exact hzero j hj
    rw [this, Matrix.mulVec_zero] at hG
    exact zero_ne_one hG
  have h (i : Fin 3) := hR.2 ({i}ᶜ)
  simp only [compl_compl, hs, Nat.cast_zero, Nat.cast_one, sub_zero] at h
  refine ⟨hR.1, ?_, ?_, ?_⟩
  · have he : ({2}ᶜ : Finset (Fin 3)) = {0,1} := by decide
    simpa [he] using h 2
  · have he : ({1}ᶜ : Finset (Fin 3)) = {0,2} := by decide
    simpa [he] using h 1
  · have he : ({0}ᶜ : Finset (Fin 3)) = {1,2} := by decide
    simpa [he] using h 0

def deficit : Set (Fin 3 → ℝ) :=
  {R | (∀ k, 0 ≤ R k) ∧ ∑ k, max 0 (1 - R k) ≤ 1}

lemma bin_region : (J).P_bin = deficit := by
  apply Set.Subset.antisymm
  · intro R hR
    rw [(thm_collapse_a_i J (by decide)).2] at hR
    obtain ⟨hc, hpos, hsum⟩ := hR
    obtain ⟨_, h01,h02,h12⟩ := cut_necessary a h0 h1 hc
    norm_num [Fin.sum_univ_three] at hsum
    refine ⟨hpos, ?_⟩
    rw [Fin.sum_univ_three]
    have := hpos 0
    have := hpos 1
    have := hpos 2
    simp only [max_def]
    split_ifs <;> linarith
  · intro R hR
    obtain ⟨hpos,h⟩ := hR
    rw [Fin.sum_univ_three] at h
    let w : Fin 3 → ℝ := ![1-max 0 (1-R 1)-max 0 (1-R 2), max 0 (1-R 1), max 0 (1-R 2)]
    have hw : ∀ i, 0 ≤ w i := by
      intro i; fin_cases i
      · change 0 ≤ 1 - max 0 (1-R 1) - max 0 (1-R 2)
        linarith [le_max_left (0 : ℝ) (1 - R 0)]
      · exact le_max_left _ _
      · exact le_max_left _ _
    have ht : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_three]; ring
    have hv : (∑ i, w i • vertex i) ∈ (J).P_bin :=
      (P_bin_isClosed_and_convex J).2.sum_mem (fun i _ => hw i) ht (fun i _ => pair a h0 h1 i)
    obtain ⟨v,hv,hvle⟩ := hv
    refine ⟨v,hv,fun i => (hvle i).trans ?_⟩
    have h0' := le_max_right (0 : ℝ) (1 - R 0)
    have h1' := le_max_right (0 : ℝ) (1 - R 1)
    have h2' := le_max_right (0 : ℝ) (1 - R 2)
    fin_cases i <;> simp [Fin.sum_univ_three, vertex, indicatorVec, w, -sub_nonneg] <;> linarith

theorem thm_linear :
    (J).R_lin = (J).P_bin ∧ (J).P_bin = deficit ∧ R_Z_lin_star J = 2/3 := by
  have hl := (thm_collapse_a_i J (by decide)).1
  have hb := bin_region a h0 h1
  refine ⟨hl,hb,?_⟩
  unfold R_Z_lin_star
  rw [hl,hb]
  have hu : (fun _ => (2:ℝ)/3) ∈ deficit := by
    constructor
    · intro k; norm_num
    · norm_num [Fin.sum_univ_three]
  have hh : ∀ r : ℝ, (fun _ => r) ∈ deficit → 2/3 ≤ r := by
    intro r hr
    have := hr.2
    rw [Fin.sum_univ_three] at this
    linarith [le_max_right (0 : ℝ) (1-r)]
  exact le_antisymm (csInf_le ⟨2/3, fun r hr => hh r hr⟩ hu)
    (le_csInf ⟨2/3,hu⟩ fun r hr => hh r hr)

/-- The graph of Frobenius and its scalar multiple are complementary whenever
the scalar is outside the prime subfield. -/
theorem frobenius_section (p : ℕ) [Fact p.Prime] [CharP F p] (ha : a ∉ (⊥ : Subfield F)) :
    ∃ s : DetSection J 2, (∀ u v, s.toFun (u+v) = s.toFun u + s.toFun v) ∧ ∀ k, s.coordEntropyVec k ≤ 1/2 := by
  have hne : a ^ p ≠ a := fun h => ha ((Subfield.mem_bot_iff_pow_eq_self F p).mpr h)
  let g (x : F) : Fin 2 → F := ![x,x^p]
  let B (v : F × F) : F × F := (v.1 + a * v.2, v.1^p + a * v.2^p)
  have hinj : Function.Injective B := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    have h₁ : x + a * y = z + a * w := congrArg Prod.fst h
    have h₂ : x^p + a * y^p = z^p + a * w^p := congrArg Prod.snd h
    have h₃ := congrArg (fun b : F => b ^ p) h₁
    simp only [add_pow_char, mul_pow] at h₃
    have h₄ : (a^p-a) * (y^p-w^p) = 0 := by
      linear_combination h₃ - h₂
    have hpow := (mul_eq_zero.mp h₄).resolve_left (sub_ne_zero.mpr hne)
    rw [← sub_pow_char] at hpow
    have hy := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
    subst w
    exact Prod.ext (add_right_cancel h₁) rfl
  have hsur := (Finite.injective_iff_surjective).mp hinj
  choose D hD using hsur
  let f (u : Matrix (Fin 1) (Fin 2) F) : Fin 3 → F :=
    let v := D (u 0 0, u 0 1)
    ![0 - (v.1+v.2), v.1, v.2]
  let s : DetSection J 2 :=
    { hL := by decide
      toFun := fun u => Matrix.of fun k => g (f u k)
      ker_F := by
        intro u; ext i j; fin_cases j <;>
          simp [instK3, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
            Matrix.zero_apply, f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            one_mul, -zero_sub, sub_pow_char, add_pow_char, zero_pow (Fact.out : Nat.Prime p).ne_zero] <;> ring
      sec_G := by
        intro u; ext i j; fin_cases i
        have h := hD (u 0 0,u 0 1)
        fin_cases j
        · simpa [instK3, Matrix.mul_apply, Fin.sum_univ_three, f, g, B] using congrArg Prod.fst h
        · simpa [instK3, Matrix.mul_apply, Fin.sum_univ_three, f, g, B] using congrArg Prod.snd h }
  have hd (x y : F × F) : D (x+y) = D x + D y := by
    apply hinj
    have hb (v w : F × F) : B (v+w) = B v + B w := by
      ext <;> simp [B,add_pow_char] <;> ring
    rw [hb,hD,hD,hD]
  refine ⟨s,?_,fun k => ?_⟩
  · intro u v
    have hh : D (u 0 0 + v 0 0,u 0 1 + v 0 1) = D (u 0 0,u 0 1) + D (v 0 0,v 0 1) :=
      hd (u 0 0,u 0 1) (v 0 0,v 0 1)
    have hf (k : Fin 3) : f (u+v) k = f u k + f v k := by
      fin_cases k <;> simp [f,hh] <;> ring
    ext i j; fin_cases j <;> simp [s,g,hf,add_pow_char]
  let ψ := fun u => f u k
  have h : Hq (Fintype.card F) (ProbDist.uniform (α := Matrix (Fin 1) (Fin 2) F)) (g ∘ ψ) ≤ 1 := by
    unfold Hq
    exact (div_le_one (log2_pos_of_two_le Fintype.one_lt_card)).mpr
      ((H2_map_le _ ψ g).trans (H2_le_log2_card _ ψ))
  unfold DetSection.coordEntropyVec
  push_cast
  exact div_le_div_of_nonneg_right h (by norm_num)

lemma time_share {x y z : Fin 3 → ℝ} (hx : x ∈ (J).R_ind) (hy : y ∈ (J).R_ind)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : ∀ i, t * x i + (1-t) * y i ≤ z i) : z ∈ (J).R_ind := by
  rw [prop_foundations_a_ind] at hx hy ⊢
  obtain ⟨u, hu, hu'⟩ := hx
  obtain ⟨v, hv, hv'⟩ := hy
  have hs : 0 ≤ 1-t := sub_nonneg.mpr ht'
  exact ⟨_, closure_H_set_convex J hu hv ht hs (by ring), fun i =>
    (add_le_add (mul_le_mul_of_nonneg_left (hu' i) ht)
      (mul_le_mul_of_nonneg_left (hv' i) hs)).trans (hz i)⟩

theorem thm_nonprime (p : ℕ) [Fact p.Prime] [CharP F p] (ha : a ∉ (⊥ : Subfield F)) :
    (J).R_ind = (J).P_cut ∧ (J).P_cut = cuts ∧ R_Z_star J = 1/2 ∧ (J).R_lin ⊂ (J).R_ind := by
  obtain ⟨s,_,hs⟩ := frobenius_section a h0 h1 p ha
  have hh : (fun _ => (1 : ℝ)/2) ∈ (J).R_ind := by
    rw [prop_foundations_a_ind]
    exact ⟨s.coordEntropyVec, subset_closure ⟨2,s,rfl⟩, hs⟩
  have hc : cuts ⊆ (J).R_ind := by
    intro R hR
    obtain ⟨hp,h01,h02,h12⟩ := hR
    have mix (i : Fin 3) (hi : R i ≤ 1/2) : R ∈ (J).R_ind := by
      have hv := R_lin_subset_R_ind J (P_bin_sub_R_lin J (pair a h0 h1 i))
      refine time_share a h0 h1 hh hv (2*R i) (by linarith [hp i]) (by linarith) ?_
      intro j
      fin_cases i <;> fin_cases j <;> simp [vertex,indicatorVec] <;> linarith
    by_cases h : ∃ i, R i ≤ 1/2
    · obtain ⟨i,hi⟩ := h; exact mix i hi
    push Not at h
    exact time_share a h0 h1 hh hh 0 le_rfl (by norm_num) (fun i => by linarith [h i])
  have hi := prop_foundations_b J
  have hn := cut_necessary a h0 h1
  refine ⟨Set.Subset.antisymm hi (hn.trans hc), Set.Subset.antisymm hn (hc.trans hi), ?_, ?_⟩
  · have hl : ∀ r : ℝ, (fun _ => r) ∈ (J).R_ind → 1/2 ≤ r := by
      intro r hr
      have := (hn (hi hr)).2.1
      linarith
    exact le_antisymm (csInf_le ⟨1/2,fun r hr => hl r hr⟩ hh)
      (le_csInf ⟨1/2,hh⟩ fun r hr => hl r hr)
  · refine ⟨R_lin_subset_R_ind J, fun h => ?_⟩
    have he := h hh
    rw [(thm_linear a h0 h1).1, bin_region a h0 h1] at he
    have := he.2
    norm_num [Fin.sum_univ_three] at this

end ThreeUsers
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
