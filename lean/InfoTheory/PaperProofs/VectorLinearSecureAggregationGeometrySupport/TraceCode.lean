import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.CodeInstance
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarksB
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Quadric

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TraceCode
open VLSAInstance
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
noncomputable section
abbrev V (L : ℕ) := Fin L → ZMod 2
abbrev Mat (L : ℕ) := Matrix (Fin L) (Fin L) (ZMod 2)
abbrev Points (L : ℕ) := {p : V L × V L // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dotProduct p.1 p.2 = 1}
variable {K L : ℕ} (e : Fin K ≃ Points L)

def ev : Mat L →ₗ[ZMod 2] (Fin K → ZMod 2) where
  toFun X i := dotProduct (e i).1.1 (X.mulVec (e i).1.2)
  map_add' X Y := by ext; simp [Matrix.add_mulVec,dotProduct_add]
  map_smul' c X := by ext; simp [Matrix.smul_mulVec,dotProduct_smul]

lemma recover (hL : 3 ≤ L) (X : Mat L) (u : V L)
    (h : ∀ i, (e i).1.1 ≠ u → ev e X i = 0) : X = 0 := by
  have hz (v : V L) (hv : v ≠ u) (w : V L) : dotProduct v (X.mulVec w) = 0 := by
    by_cases h0 : v = 0
    · simp [h0]
    have ht (y : V L) (hy : dotProduct v y = 1) : dotProduct v (X.mulVec y) = 0 := by
      have hn : y ≠ 0 := by intro h; simp [h] at hy
      let p : Points L := ⟨(v,y), h0,hn,hy⟩
      have hh := h (e.symm p) (by rw [e.apply_symm_apply]; exact hv)
      change dotProduct (e (e.symm p)).1.1 (X.mulVec (e (e.symm p)).1.2) = 0 at hh
      rwa [e.apply_symm_apply] at hh
    by_cases hw : dotProduct v w = 1
    · exact ht w hw
    have hw' := (by decide : ∀ x : ZMod 2, x ≠ 1 → x = 0) _ hw
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    have hi' := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hi
    let y : V L := Pi.single i 1
    have hy : dotProduct v y = 1 := by simp [y,dotProduct,Pi.single_apply,hi']
    have hwy := ht (w+y) (by rw [dotProduct_add,hw',hy,zero_add])
    rwa [Matrix.mulVec_add,dotProduct_add,ht y hy,add_zero] at hwy
  ext i j
  have hrow (w : V L) : dotProduct (Pi.single i 1) (X.mulVec w) = 0 := by
    by_cases hi : Pi.single i 1 = u
    · let j : Fin L := if i = ⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have hn : j ≠ i := by
        unfold j;split
        · rename_i he;rw [he];exact fun h => Nat.one_ne_zero (congrArg Fin.val h)
        · rename_i he;exact Ne.symm he
      let v : V L := Pi.single j 1
      have ha : v ≠ u := by rw [← hi];intro ha;simpa [v,Pi.single_eq_of_ne hn] using congrFun ha j
      have hb : Pi.single i 1 - v ≠ u := by
        rw [← hi];intro hb; simpa [v,Pi.single_eq_of_ne hn] using congrFun hb j
      have hh := hz _ hb w
      rwa [sub_dotProduct,hz v ha w,sub_zero] at hh
    exact hz _ hi w
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using hrow (Pi.single j 1)

theorem family (hL : 3 ≤ L) :
    ∃ K, K = (2 ^ L - 1) * 2 ^ (L - 1) ∧
      ∃ (I : VLSAInstance (ZMod 2) (K - L*L) 1 K) (e : Fin K ≃ Points L),
      Function.Injective (ev e) ∧
      (∀ c, I.F.mulVec c = 0 ↔ ∃ X, c = ev e X) ∧
      (∀ X, I.G.mulVec (ev e X) 0 = Matrix.trace X) ∧
      (∃ s : DetSection I L, s.IsLinear ∧ ∀ k, s.coordEntropyVec k ≤ 1 / (L : ℝ)) ∧
      R_Z_star I = 1 / (L : ℝ) ∧ R_Z_lin_star I = 1 / (L : ℝ) ∧
      ((2 ^ (L - 1) + 1 : ℕ) : ℝ) / (2 * (2 ^ L - 1 : ℕ) : ℝ) ≤ I.R_Z_bin_star ∧
      (1 : ℝ) / 4 < ((2 ^ (L - 1) + 1 : ℕ) : ℝ) / (2 * (2 ^ L - 1 : ℕ) : ℝ) := by
  let e := (Fintype.equivFin (Points L)).symm
  have hi : Function.Injective (ev e) := by
    intro X Y h
    exact sub_eq_zero.mp (recover e hL (X-Y) 0 (fun i _ => by rw [map_sub,h,sub_self]; rfl))
  have hc (k) : Pi.single k 1 ∉ LinearMap.range (ev e) := by
    rintro ⟨X,hX⟩
    have hx := recover e hL X (e k).1.1 (by
      intro i h
      rw [hX,Pi.single_eq_of_ne (show i ≠ k by intro h'; exact h (h' ▸ rfl))])
    simpa [hx] using congrFun hX k
  let i : Fin L := ⟨0,by omega⟩
  obtain ⟨I,hk,hg⟩ := code_instance (M := Fintype.card (Points L) - L*L)
    (ev e) (Matrix.traceLinearMap (Fin L) (ZMod 2) (ZMod 2)) hi hc (Matrix.single i i 1)
    (by simp) (by simp [Mat,Module.finrank_matrix])
  obtain ⟨hK,hb⟩ := thm_binary_benchmarks_b_bilinear_trace hL I e (by
    intro c;rw [hk]; exact exists_congr fun X => funext_iff) hg
  exact ⟨_,hK,I,e,hi,hk,hg,hb⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TraceCode

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Quadric
open VLSAInstance
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
noncomputable section
abbrev Ten := Fin 10 → ZMod 2
def up (b : Ten) : Mat :=
  !![b 0, b 4, b 5, b 6; 0, b 1, b 7, b 8; 0, 0, b 2, b 9; 0, 0, 0, b 3]

def compress (X : Mat) : Ten :=
  ![X 0 0,X 1 1,X 2 2,X 3 3,X 0 1+X 1 0,X 0 2+X 2 0,X 0 3+X 3 0,
    X 1 2+X 2 1,X 1 3+X 3 1,X 2 3+X 3 2]

lemma reduce (X : Mat) : q (up (compress X)) = q X := by
  ext v
  simp [up,compress,q,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]; ring

def upper : Ten →ₗ[ZMod 2] Mat where
  toFun := up
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [up]
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp [up]

variable (e : Fin 15 ≃ Points)

def evaluate : Ten →ₗ[ZMod 2] (Fin 15 → ZMod 2) where
  toFun x i := q (upper x) (e i).1
  map_add' x y := by ext; simp [q,Matrix.add_mulVec,dotProduct_add]
  map_smul' c x := by ext; simp [q,Matrix.smul_mulVec,dotProduct_smul]

lemma detect (b : Ten) (hb : evaluate e b = 0) : b = 0 := by
  have hv (v : V) : q (up b) v = 0 := by
    by_cases h : v = 0
    · simp [q,h]
    have hh := congrFun hb (e.symm ⟨v,h⟩)
    change q (up b) (e (e.symm ⟨v,h⟩)).1 = 0 at hh
    rwa [e.apply_symm_apply] at hh
  have hd (i : Fin 4) : up b i i = 0 := by
    simpa [q,Matrix.mulVec,dotProduct,Pi.single_apply] using hv (Pi.single i 1)
  have ho (i j : Fin 4) : up b i j + up b j i = 0 := by
    have hh := hv (Pi.single i 1+Pi.single j 1)
    rw [q,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add] at hh
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply,hd] using hh
  ext i
  fin_cases i
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact hd 3
  · simpa [up] using ho 0 1
  · simpa [up] using ho 0 2
  · simpa [up] using ho 0 3
  · simpa [up] using ho 1 2
  · simpa [up] using ho 1 3
  · simpa [up] using ho 2 3

lemma distance (k : Fin 15) : Pi.single k 1 ∉ LinearMap.range (evaluate e) := by
  rintro ⟨b,h⟩
  have hn : q (up b) ≠ 0 := by
    intro hz
    have hh := congrFun h k
    change q (up b) (e k).1 = (Pi.single k 1 : Fin 15 → ZMod 2) k at hh
    simp [hz] at hh
  have hw := evalRM2_min_weight_binary (by decide : Fintype.card (ZMod 2) = 2)
    4 (by decide) _ (rm _) hn
  have hs : (Finset.univ.filter fun v => q (up b) v ≠ 0) ⊆ {(e k).1} := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hv0 : v ≠ 0 := by intro h;simp [h,q] at hv'
    let p : Points := ⟨v,hv0⟩
    have hk : e.symm p = k := by
      by_contra hh
      have ht := congrFun h (e.symm p)
      change q (up b) (e (e.symm p)).1 = (Pi.single k 1 : Fin 15 → ZMod 2) (e.symm p) at ht
      rw [e.apply_symm_apply,Pi.single_eq_of_ne hh] at ht
      exact hv' ht
    rw [← hk,e.apply_symm_apply];exact Finset.mem_singleton_self _
  have := Finset.card_le_card hs
  rw [Finset.card_singleton] at this
  exact (by decide : ¬ 2^(4-2) ≤ 1) (hw.trans this)

theorem witness :
    ∃ (I : VLSAInstance (ZMod 2) 5 1 15) (e : Fin 15 ≃ Points),
      (∀ c, I.F.mulVec c = 0 ↔ ∃ X : Mat, ∀ k, c k = q X (e k).1) ∧
      (∀ X, I.G.mulVec (fun k => q X (e k).1) 0 = Matrix.trace X) ∧
      R_Z_star I = 1/4 ∧ R_Z_lin_star I = 1/4 ∧
      (fun _ => (1:ℝ)/4) ∈ I.R_lin_single 4 ∧ I.R_Z_bin_star = 4/15 := by
  let e := (Fintype.equivFinOfCardEq (α := Points) (n := 15) (by
    simp [Points,V,Fintype.card_fun,ZMod.card])).symm
  let g := (Matrix.traceLinearMap (Fin 4) (ZMod 2) (ZMod 2)).comp upper
  have hi : Function.Injective (evaluate e) :=
    fun x y h => sub_eq_zero.mp (detect e _ (by rw [map_sub,h,sub_self]))
  obtain ⟨I,hk,hg⟩ := code_instance (M:=5) (evaluate e) g hi (distance e)
    (Pi.single 0 1) (by decide +revert) (by simp [Ten])
  have hker (c) : I.F.mulVec c = 0 ↔ ∃ X : Mat, ∀ k, c k = q X (e k).1 := by
    rw [hk]
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨up x,fun _ => rfl⟩
    · rintro ⟨X,hX⟩
      refine ⟨compress X,funext fun k => ?_⟩
      change c k = q (up (compress X)) (e k).1
      rw [reduce,hX]
  have hG (X) : I.G.mulVec (fun k => q X (e k).1) 0 = Matrix.trace X := by
    rw [← reduce X]
    exact (hg (compress X)).trans (by simp [g,upper,up,compress,Matrix.trace,Matrix.diag,Fin.sum_univ_succ])
  exact ⟨I,e,hker,hG,thm_binary_benchmarks_c_quadric I e hker hG⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Quadric
