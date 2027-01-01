import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryMSZ
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Punctured
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

theorem no_security {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {M K : ℕ} (I : VLSAInstance F M 0 K) :
    I.R_ind = I.R_lin ∧ I.R_lin = I.P_bin ∧ I.P_bin = I.P_cut := by
  have h1 := P_bin_sub_R_lin I
  have h2 := R_lin_subset_R_ind I
  have h3 := prop_foundations_b I
  have h4 : I.P_cut ⊆ I.P_bin := by
    intro R hR
    exact ⟨indicatorVec ∅, subset_convexHull ℝ _ ⟨∅,Nat.eq_zero_of_le_zero (rho_le_N I _),rfl⟩,
      fun i => by simpa [indicatorVec] using hR.1 i⟩
  exact ⟨Set.Subset.antisymm (h3.trans (h4.trans h1)) h2,
    Set.Subset.antisymm (h2.trans (h3.trans h4)) h1,Set.Subset.antisymm (h1.trans (h2.trans h3)) h4⟩


theorem two_values {F : Type} [Field F] [Fintype F] [DecidableEq F] {N K : ℕ}
    (I : VLSAInstance F 1 N K) (hn : 1 ≤ N) (u : Fin N → F) (hu : u ≠ 0)
    (a b c : F) (hab : a ≠ b)
    (hv : ∀ k,let t := (I.F 0 k)⁻¹ * (∑ i,u i * I.G i k) + c
      t = a ∨ t = b) : I.R_ind = I.R_lin ∧ I.R_lin = I.P_bin := by
  apply thm_collapse_b_ii I hn
  have h := sub_ne_zero.mpr hab.symm
  refine ⟨(b-a)⁻¹ • u,(b-a)⁻¹*(c-a),smul_ne_zero (inv_ne_zero h) hu,fun k => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rw [show (I.F 0 k)⁻¹*((b-a)⁻¹ * ∑ i,u i * I.G i k) + (b-a)⁻¹*(c-a) =
    (b-a)⁻¹*((I.F 0 k)⁻¹*(∑ i,u i * I.G i k) + c - a) by ring]
  rcases hv k with he|he
  · left;rw [he,sub_self,mul_zero]
  right;rw [he,inv_mul_cancel₀ h]

theorem binary_scalar {N K : ℕ} (I : VLSAInstance (ZMod 2) 1 N K) (hn : 1 ≤ N) :
    I.R_ind = I.R_lin ∧ I.R_lin = I.P_bin := by
  refine thm_collapse_b_ii I hn ⟨fun i => if i = ⟨0,hn⟩ then 1 else 0,0,?_,fun _ => ?_⟩
  · intro he;have := congrFun he ⟨0,hn⟩;simp at this
  exact (show ∀ x : ZMod 2,x=0 ∨ x=1 by decide) _

theorem binary_line {M N K : ℕ} (I : VLSAInstance (ZMod 2) M N K) (hn : 1 ≤ N)
    (H : AdaptedBasis I 1) : I.R_ind = I.R_lin ∧ I.R_lin = I.P_bin := by
  refine thm_collapse_b_iii I hn H 0 1 (by simp) ?_
  intro k _
  refine ⟨fun i => ((-(H.H2 k 0)⁻¹) • H.H1 k) i == 1,?_⟩
  ext i
  simp only [zero_add,Matrix.one_mulVec]
  exact (show ∀ x : ZMod 2,x = if (x == 1) = true then 1 else 0 by decide) _

abbrev V (d : ℕ) := Fin d → ZMod 2
variable {d M : ℕ} (hd : 3 ≤ d) (e : Fin (2^d-1) ≃ {v : V d // v ≠ 0})

include hd in
lemma sum_coords (i : Fin d) : ∑ k,(e k).1 i = 0 := by
  have hf : ∑ k,(e k).1 i = ∑ v ∈ (Finset.univ : Finset (V d)).erase 0,v i := by
    refine Finset.sum_bij (fun k _ => (e k).1)
      (fun k _ => Finset.mem_erase.mpr ⟨(e k).2,Finset.mem_univ _⟩)
      (fun k _ j _ h => e.injective (Subtype.ext h))
      (fun v hv => ⟨e.symm ⟨v,(Finset.mem_erase.mp hv).1⟩,Finset.mem_univ _,by simp⟩)
      (fun _ _ => rfl)
  rw [hf]
  have he : ∑ v ∈ (Finset.univ : Finset (V d)).erase 0,v i = ∑ v : V d,v i := by
    simpa using Finset.add_sum_erase Finset.univ (fun v : V d => v i) (Finset.mem_univ 0)
  rw [he,Fintype.sum_equiv (Equiv.piSplitAt i (fun _ => ZMod 2)) (fun v => v i) Prod.fst (fun _ => rfl),
    Fintype.sum_prod_type]
  have hc : Fintype.card ({j : Fin d // j ≠ i} → ZMod 2) = 2^(d-1) := by
    simp [Fintype.card_fun,Fintype.card_subtype_compl,ZMod.card]
  have h0 : ((2:ZMod 2)^(d-1)) = 0 := by rw [show (2:ZMod 2)=0 by decide,zero_pow (by omega)]
  simp [hc,nsmul_eq_mul,h0]

include hd in
theorem basis (I : VLSAInstance (ZMod 2) M 1 (2^d-1))
    (hf : ∀ c,I.F.mulVec c = 0 ↔ ∃ (a : ZMod 2) (v : V d),
      ∀ k,c k = a+dotProduct v (e k).1) (hg : ∀ k,I.G 0 k=1) :
    ∃ H : AdaptedBasis I d, (∀ k,H.H1 k 0=1) ∧ (∀ k j,H.H2 k j=(e k).1 j) := by
  let A : Matrix (Fin (2^d-1)) (Fin 1) (ZMod 2) := Matrix.of fun _ _ => 1
  let B : Matrix (Fin (2^d-1)) (Fin d) (ZMod 2) := Matrix.of fun k => (e k).1
  have hA : I.F*A = 0 := by
    have h := (hf (fun _ => 1)).mpr ⟨1,0,fun _ => by simp⟩
    ext i j;exact congrFun h i
  have hB : I.F*B = 0 := by
    ext i j
    have h := (hf (fun k => (e k).1 j)).mpr ⟨0,Pi.single j 1,fun k => by
      simp [dotProduct,Pi.single_apply]⟩
    exact congrFun h i
  have hGA : I.G*A = 1 := by
    ext i j;rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    have h : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
    simp [A,Matrix.mul_apply,hg,nsmul_eq_mul,Nat.cast_sub h,show (2:ZMod 2)=0 by decide,
      zero_pow (show d ≠ 0 by omega)]
  have hGB : I.G*B = 0 := by
    ext i j;rw [Subsingleton.elim i 0]
    simpa [B,Matrix.mul_apply,hg] using sum_coords hd e j
  refine ⟨⟨A,B,hA,hB,hGA,hGB,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
  intro c hc
  obtain ⟨a,v,hv⟩ := (hf c).mp hc
  exact ⟨fun _ => a,v,by ext k;simp [A,B,Matrix.mulVec,hv,dotProduct,mul_comm]⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Punctured
