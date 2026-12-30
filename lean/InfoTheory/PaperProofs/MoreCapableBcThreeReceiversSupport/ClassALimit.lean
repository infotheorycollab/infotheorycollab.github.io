import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassAContinuity
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassASplit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

lemma compact_bounds {I S : Type} [TopologicalSpace S] [CompactSpace S]
    (a : I → ℝ) (b : I → S → ℝ) (hb : ∀ i, Continuous (b i))
    (h : ∀ ε : ℝ, 0 < ε → ∃ x : S, ∀ i, a i ≤ b i x + ε) :
    ∃ x : S, ∀ i, a i ≤ b i x := by
  let U := {ε : ℝ // 0 < ε}
  have : Nonempty U := ⟨⟨1,one_pos⟩⟩
  let t : U → Set S := fun ε => {x | ∀ i, a i ≤ b i x + ε.val}
  have hc (ε : U) : IsClosed (t ε) := by
    have he : t ε = ⋂ i, {x | a i ≤ b i x + ε.val} := by ext; simp [t]
    rw [he]
    exact isClosed_iInter fun i => isClosed_le continuous_const ((hb i).add continuous_const)
  have hd : Directed (· ⊇ ·) t := by
    intro x y
    refine ⟨⟨min x.val y.val,lt_min x.property y.property⟩,?_,?_⟩
    · exact fun _ hu i => (hu i).trans (add_le_add le_rfl (min_le_left _ _))
    · exact fun _ hu i => (hu i).trans (add_le_add le_rfl (min_le_right _ _))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hd (fun ε => h ε.val ε.property) (fun ε => (hc ε).isCompact) hc
  exact ⟨x,fun i => le_of_forall_pos_le_add fun ε hε =>
    (mem_iInter.mp hx (⟨ε,hε⟩ : U)) i⟩

def demand (r : Rate) : Fin 5 → ℝ :=
  ![r.2.2,r.2.1,r.1+r.2.1,r.1+r.2.1,r.1+r.2.1+r.2.2]

variable (A : DMC X Y) (B : DMC X Z) (C : DMC X T) (s : Bool)

lemma profile_cont (i : Fin 5) :
    Continuous (fun p : SmallTower X => profile A B C s (tower p) i) := by
  cases s <;> fin_cases i <;> simp only [profile,↓reduceIte,Bool.false_eq_true] <;>
    first | exact tower_info_cont C | exact tower_middle_cont B
          | exact (tower_middle_cont B).add (tower_avg_cont A)
          | exact tower_outer_cont A | exact tower_mi_cont A

theorem profile_limit (r : Rate)
    (h : ∀ ε : ℝ, 0 < ε → ∃ l : Tower X, ∀ i, demand r i ≤ profile A B C s l i + ε) :
    ∃ l : Tower X, ∀ i, demand r i ≤ profile A B C s l i := by
  have he : ∀ ε : ℝ, 0 < ε → ∃ p : SmallTower X, ∀ i,
      demand r i ≤ profile A B C s (tower p) i + ε := by
    intro ε hε
    obtain ⟨l,hl⟩ := h ε hε
    obtain ⟨p,hm,h₁,h₂,h₃,h₄⟩ := compress_tower A B C l
    refine ⟨p,fun i => ?_⟩
    simpa only [profile,hm,h₁,h₂,h₃,h₄] using hl i
  obtain ⟨p,hp⟩ := compact_bounds (demand r)
    (fun i (p : SmallTower X) => profile A B C s (tower p) i) (profile_cont A B C s) he
  exact ⟨tower p,hp⟩

open Lean in
run_cmd do
  for n in #[``compact_bounds, ``demand, ``profile_cont, ``profile_limit] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
