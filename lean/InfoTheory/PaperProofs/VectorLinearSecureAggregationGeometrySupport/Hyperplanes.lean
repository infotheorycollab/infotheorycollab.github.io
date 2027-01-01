import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Theorem 3(c). Suite 5 directly checks the finite certificate predicate
for the 255 nonzero dual masks annihilating the identity. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Hyperplanes
open VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000

abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 2)

/-- Counting repeated masks rather than rational weights clears denominator
180. Suite 5 checks every one of the 256 matrices on each hyperplane. -/
def Certificates : Prop :=
  ∀ n : Mat →ₗ[ZMod 2] ZMod 2, n ≠ 0 → n 1 = 0 →
    ∃ a : Fin 180 → Mat →ₗ[ZMod 2] ZMod 2, (∀ j, a j 1 = 1) ∧
      ∀ X : Mat, n X = 0 → (Finset.univ.filter fun j => a j X ≠ 0).card ≤ 60 * X.rank

variable {K M d : ℕ} {inst : VLSAInstance (ZMod 2) M 1 K}
    (H : AdaptedBasis inst d) (A : Fin d → Mat)

lemma functional_support (a : Mat →ₗ[ZMod 2] ZMod 2) (ha : a 1 = 1) :
    inst.rho (Finset.univ.filter fun k => a (squarePencil (H.H1 k 0) (H.H2 k) A) ≠ 0) = 1 := by
  let V : Matrix (Fin d) (Fin 1) (ZMod 2) := Matrix.of fun j _ => a (A j)
  refine rho_eq_N_of_supported_right_inv inst _ (H.H1 + H.H2 * V) ?_ ?_ ?_
  · rw [Matrix.mul_add,← Matrix.mul_assoc,H.FH1,H.FH2,Matrix.zero_mul,add_zero]
  · rw [Matrix.mul_add,← Matrix.mul_assoc,H.GH1,H.GH2,Matrix.zero_mul,add_zero]
  intro k hk i
  rw [Subsingleton.elim i (0 : Fin 1)]
  simpa [squarePencil,ha,V,Matrix.mul_apply,smul_eq_mul] using hk

theorem collapse (hc : Certificates) (S : Submodule (ZMod 2) Mat)
    (hs : S < ⊤) (h1 : (1 : Mat) ∈ S) (ha : ∀ i, A i ∈ S) :
    (fun k => ((squarePencil (H.H1 k 0) (H.H2 k) A).rank : ℝ)/3) ∈ inst.P_bin := by
  obtain ⟨n,hn,hns⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hs inferInstance
  have hz (X : Mat) (hx : X ∈ S) : n X = 0 :=
    by simpa [hns] using (show n X ∈ S.map n from ⟨X,hx,rfl⟩)
  obtain ⟨a,hia,hbound⟩ := hc n hn (hz _ h1)
  let X (k : Fin K) := squarePencil (H.H1 k 0) (H.H2 k) A
  have hx (k : Fin K) : X k ∈ S :=
    S.add_mem (S.smul_mem _ h1) (S.sum_mem fun j _ => S.smul_mem _ (ha j))
  let I (j : Fin 180) := Finset.univ.filter fun k => a j (X k) ≠ 0
  let w : Fin 180 → ℝ := fun _ => 1/180
  have hw : ∑ j, w j = 1 := by norm_num [w]
  refine ⟨∑ j, w j • indicatorVec (I j), (convex_convexHull ℝ _).sum_mem
    (fun j _ => by unfold w; positivity) hw (fun j _ =>
      subset_convexHull ℝ _ ⟨I j,functional_support H A _ (hia j),rfl⟩), fun k => ?_⟩
  let T := Finset.univ.filter fun j => a j (X k) ≠ 0
  have he : (∑ j, w j • indicatorVec (I j)) k = (T.card:ℝ)/180 := by
    rw [Finset.sum_apply]
    calc
      _ = ∑ _j ∈ T, (1:ℝ)/180 := by
        unfold T; rw [Finset.sum_filter]; simp [w,indicatorVec,I]
      _ = _ := by simp; ring
  have hb : (T.card:ℝ) ≤ 60 * (X k).rank := by exact_mod_cast hbound (X k) (hz _ (hx k))
  rw [he]
  change _ ≤ ((X k).rank : ℝ)/3
  linarith

theorem small (hc : Certificates) (hd : d ≤ 7) :
    (fun k => ((squarePencil (H.H1 k 0) (H.H2 k) A).rank : ℝ)/3) ∈ inst.P_bin := by
  let u : Fin (d+1) → Mat := Fin.cons 1 A
  let S := Submodule.span (ZMod 2) (Set.range u)
  have hs : S < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    have hl : Module.finrank (ZMod 2) S ≤ Fintype.card (Fin (d+1)) :=
      finrank_range_le_card (R := ZMod 2) u
    have he : Module.finrank (ZMod 2) Mat = 9 := by simp [Mat,Module.finrank_matrix]
    rw [Fintype.card_fin] at hl
    omega
  apply collapse H A hc S hs
  · exact Submodule.subset_span ⟨0,by simp [u]⟩
  · intro i; exact Submodule.subset_span ⟨i.succ,by simp [u]⟩

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Hyperplanes
