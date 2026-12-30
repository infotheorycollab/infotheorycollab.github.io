import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.GapChain
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerSingle
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.TimeShare

/-! The posterior given a pair of distinct letters is uniform on its two endpoints.
Exchange symmetry gives the same lower bound for both coordinate entropies. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
open Bridge Shearer
open scoped Classical
variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] {q : ℕ}

def residual (P : ProbDist X) (W : DMC X Y) (f : X → A) :=
  given (W.joint P) (f ∘ Prod.fst) Prod.snd

theorem residual_subadditive (P : ProbDist (X × X)) (W : DMC (X × X) Y) :
    residual P W id ≤ residual P W Prod.fst + residual P W Prod.snd := by
  let J := W.joint P
  let a := fun w : (X × X) × Y => (w.1.1,w.2)
  let b := fun w : (X × X) × Y => (w.1.2,w.2)
  have h : H J (pair Prod.fst Prod.snd) + H J Prod.snd ≤ H J a + H J b := by
    apply H_sub <;> simp only [a,b,pair,Prod.mk.injEq]
    · exact fun _ _ e => e.2
    · exact fun _ _ e => e.2
    · exact fun _ _ e f => ⟨Prod.ext e.1 f.1,e.2⟩
  change H J (pair Prod.fst Prod.snd) - H J Prod.snd ≤
    H J a - H J Prod.snd + (H J b - H J Prod.snd)
  linarith

theorem pair_entropy [NeZero q] (h : 2 ≤ Fintype.card (Letter q)) :
    residual ProbDist.uniform (pairChan h) id = 1 := by
  let J := (pairChan h).joint ProbDist.uniform
  have b : ∀ z : Pair (Letter q), (∑ x, negPLogP (J.pmf (x,z))) =
      negPLogP (J.snd.pmf z) + J.snd.pmf z := by
    rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | _ a b =>
      have e : a ≠ b := mt Sym2.mk_isDiag_iff.mpr hz
      let w := (1:ℝ) / Fintype.card (Letter q) * (1 / ((Fintype.card (Letter q):ℝ)-1))
      have t : ∀ x, J.pmf (x,⟨s(a,b),hz⟩) = if x = a ∨ x = b then w else 0 := by
        intro x
        simp [J,DMC.joint,ProbDist.uniform,pairChan,Sym2.mem_iff,w,mul_ite]
      have hw : 0 ≤ w := by simpa [t] using J.nonneg (a,⟨s(a,b),hz⟩)
      have d : ∀ f : ℝ → ℝ, f 0 = 0 →
          ∑ x, f (J.pmf (x,⟨s(a,b),hz⟩)) = 2 * f w := by
        intro f hf
        rw [← Finset.sum_subset (Finset.subset_univ ({a,b} : Finset (Letter q)))]
        · simp [Finset.sum_pair e, t, two_mul]
        · intro x _ hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [t, ite_eq_right hx, hf]
      have m : J.snd.pmf ⟨s(a,b),hz⟩ = 2 * w := d id rfl
      have n : negPLogP 2 = -2 := by
        norm_num [negPLogP,log2,div_self (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne']
      rw [d negPLogP (by simp [negPLogP]),m,negPLogP_mul (by norm_num) hw,n]
      ring
  have a : J.map Prod.snd = J.snd := Continuity.map_right J
  change shannonEntropy (J.map id) - shannonEntropy (J.map Prod.snd) = 1
  rw [shannonEntropy_map_injective J Function.injective_id, a, shannonEntropy,
    Fintype.sum_prod_type_right]
  simp_rw [b,Finset.sum_add_distrib,J.snd.sum_one]
  unfold shannonEntropy
  ring

def exchange (z : Pair (X × X)) : Pair (X × X) :=
  ⟨z.val.map Prod.swap, mt (Sym2.isDiag_map (Equiv.prodComm X X).injective).mp z.2⟩

theorem pair_symmetry [NeZero q] (h : 2 ≤ Fintype.card ((Fin q) × (Fin q))) :
    residual ProbDist.uniform (pairChan h) (@Prod.fst (Fin q) (Fin q)) =
    residual ProbDist.uniform (pairChan h) Prod.snd := by
  let J := (pairChan h).joint ProbDist.uniform
  let g := fun t : ((Fin q) × (Fin q)) × Pair ((Fin q) × (Fin q)) => (t.1.swap,exchange t.2)
  have he : Function.Involutive (@exchange (Fin q)) := by
    intro z
    apply Subtype.ext
    simp only [exchange,Sym2.map_map]
    exact congrFun (Sym2.map_id (α := (Fin q) × (Fin q))) z.val
  have eg : Function.Involutive g := fun t => Prod.ext rfl (he t.2)
  have hJ : J.map g = J := by
    apply dist_ext
    intro t
    have mem : t.1.swap ∈ (exchange t.2).val ↔ t.1 ∈ t.2.val := by
      rw [exchange, Sym2.mem_map]
      exact ⟨fun ⟨a,ha,e⟩ => (Equiv.prodComm (Fin q) (Fin q)).injective e ▸ ha,
        fun e => ⟨_,e,rfl⟩⟩
    have hm : J.pmf (g t) = J.pmf t := by
      simp only [J,DMC.joint,ProbDist.uniform,pairChan,g,mem]
    have hg : ∀ u, g u = t ↔ u = g t := fun u =>
      ⟨fun e => by rw [← e,eg u],fun e => by rw [e,eg t]⟩
    simp [ProbDist.map,hg,hm]
  unfold residual given
  apply congrArg (fun x => x - H J Prod.snd)
  change H J (fun t => (t.1.1,t.2)) = H J (fun t => (t.1.2,t.2))
  conv_lhs => rw [← hJ]
  unfold H
  rw [map_comp_eq]
  apply H_eq
  simp [g,he.injective.eq_iff]

theorem pair_half [NeZero q] (h : 2 ≤ Fintype.card ((Fin q) × (Fin q))) :
    1/2 ≤ residual ProbDist.uniform (pairChan h) (@Prod.fst (Fin q) (Fin q)) := by
  have t : ∀ a b c : ℝ, c ≤ a+b → c = 1 → a = b → 1/2 ≤ a := by
    intros; linarith
  exact t _ _ _ (residual_subadditive ProbDist.uniform (pairChan h))
    (pair_entropy h) (pair_symmetry h)

run_cmd do
  for result in #[``residual_subadditive, ``pair_entropy, ``pair_symmetry, ``pair_half] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Gap
