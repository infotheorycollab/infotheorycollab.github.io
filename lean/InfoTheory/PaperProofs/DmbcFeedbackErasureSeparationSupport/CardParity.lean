import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardTopology
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardInfo
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Gain

/-! Parity-hyperplane noises. We use n+1 receivers, so n is the number
of free coordinates in the hyperplane. -/
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical

variable {Z X U I : Type} [Fintype Z] [Fintype X] [Fintype U]
  {Y : I → Type} [∀ i, Fintype (Y i)]

theorem tuple_repr (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    {a} (ha : a ∈ tuples μ f) :
    ∃ (U : Type) (_ : Fintype U) (P : ProbDist ((Z × X) × U)),
      P.fst = μ ∧ (∀ i, 0 ≤ a.2 i ∧ a.2 i ≤ a.1) ∧
      (base μ f).1 - a.1 = Hc P (fun t => t.1.2) (fun t => (t.2,t.1.1)) ∧
      ∀ i, (base μ f).2 i - a.2 i =
        Hc P (fun t => f i t.1.2) (fun t => (t.2,t.1.1)) := by
  obtain ⟨V,inst,K,hK,rfl⟩ := ha
  let P := auxJoint μ K hK
  have hP : P.fst = μ := extend_fst _ _
  refine ⟨V,inst,P,hP,gains_bounds μ f K hK,?_⟩
  have hb := base_eq P (fun t => t.1.1) (fun t => t.1.2) f
  have he : P.map (fun t => (t.1.1,t.1.2)) = μ :=
    (Known.Operational.map_fst_eq_fst P).trans hP
  rw [he] at hb
  rw [gains_joint μ f K hK,hb]
  simp [P]

theorem scale_tuple (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
    {a} (ha : a ∈ tuples μ f) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t • a ∈ tuples μ f := by
  simpa using convex_tuples μ f ha (tuples_zero μ f) ht (sub_nonneg.mpr ht')
    (show t + (1-t) = 1 by ring)

namespace Parity
abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Even (n : ℕ) := {x : Bits (n+1) // ∑ i, x i = 0}
variable {n : ℕ}

instance evenNonempty : Nonempty (Even n) := ⟨⟨0, by simp⟩⟩

def fill (j : Fin (n+1)) (v : Bits n) : Bits (n+1) :=
  j.insertNth (-(∑ i, v i)) v

theorem fill_back (j : Fin (n+1)) (x : Bits (n+1)) (hx : ∑ i, x i = 0) :
    fill j (x ∘ j.succAbove) = x := by
  rw [Fin.sum_univ_succAbove _ j] at hx
  exact Fin.insertNth_eq_iff.mpr ⟨(eq_neg_of_add_eq_zero_left hx).symm,rfl⟩

def omitEquiv (j : Fin (n+1)) : Even n ≃ Bits n where
  toFun x := x.val ∘ j.succAbove
  invFun v := ⟨fill j v, by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [fill, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, neg_add_cancel]⟩
  left_inv x := Subtype.ext (fill_back j _ x.property)
  right_inv v := Fin.insertNth_comp_succAbove _ _ _

def law (n : ℕ) (p : ProbDist Z) : ProbDist (Z × Bits (n+1)) :=
  p.prod ((ProbDist.uniform : ProbDist (Even n)).map Subtype.val)

def coords (n : ℕ) (i : Fin n) (x : Bits n) := x i

theorem omit_uniform (p : ProbDist Z) (j : Fin (n+1)) :
    (law n p).map (fun t => (t.1, t.2 ∘ j.succAbove)) =
      p.prod (ProbDist.uniform : ProbDist (Bits n)) := by
  unfold law
  rw [map_prod' p _ (fun z => z) (fun v => v ∘ j.succAbove),map_identity,map_comp_eq]
  exact congrArg p.prod (map_uniform_equiv (omitEquiv j))

theorem law_support (p : ProbDist Z) (t : Z × Bits (n+1)) (h : (law n p).pmf t ≠ 0) :
    ∑ i, t.2 i = 0 := by
  by_contra he
  have he' : ∀ v : Even n, v.val ≠ t.2 := fun v hv => he (hv ▸ v.property)
  exact h (by simp [law,ProbDist.prod,ProbDist.map,he'])

theorem hc_bits (p : ProbDist Z) :
    Hc (p.prod (ProbDist.uniform : ProbDist (Bits n))) Prod.snd Prod.fst = (n : ℝ) := by
  rw [Hc_eq,H_swap,H,H,map_identity,Known.Operational.map_fst_eq_fst,prod_fst',
    shannonEntropy_prod,Known.shannonEntropy_uniform]
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  simp [Bits,Fintype.card_fun,ZMod.card,log2,Real.log_pow,mul_div_assoc,h2]

theorem bits_base (p : ProbDist Z) :
    base (p.prod ProbDist.uniform) (coords n) = ((n : ℝ), fun _ => 1) := by
  let P := p.prod (ProbDist.uniform : ProbDist (Bits n))
  have h := base_eq P Prod.fst Prod.snd (coords n)
  rw [map_identity,hc_bits] at h
  rw [h]
  refine Prod.ext rfl (funext fun i => ?_)
  let b (j : Fin n) := Hc P (fun t => t.2 j) Prod.fst
  have hb (j : Fin n) : b j ≤ 1 := by
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    simpa [ZMod.card,log2,h2] using Hc_card P (fun t => t.2 j) Prod.fst
  change b i = 1
  by_contra he
  have hl := sum_lt_sum (s := univ) (fun j _ => hb j)
    ⟨i,mem_univ i,lt_of_le_of_ne (hb i) he⟩
  have hs : (n : ℝ) ≤ ∑ j, b j := (hc_bits p).symm.le.trans (Hc_pi_le P Prod.snd Prod.fst)
  exact (not_lt.mpr hs) (by simpa using hl)

theorem parity_base (p : ProbDist Z) (hn : 0 < n) :
    base (law n p) (coords (n+1)) = ((n : ℝ),fun _ => 1) := by
  let P := law n p
  have h := base_eq P Prod.fst Prod.snd (coords (n+1))
  rw [map_identity] at h
  have he (j : Fin (n+1)) := base_eq P Prod.fst (fun t => t.2 ∘ j.succAbove) (coords n)
  have eh (j : Fin (n+1)) := (he j).symm.trans
    ((congrArg (fun d => base d (coords n)) (omit_uniform p j)).trans (bits_base p))
  rw [h]
  refine Prod.ext ?_ (funext fun i => ?_)
  · have e := congrArg Prod.fst (eh 0)
    refine le_antisymm ?_ ?_
    · exact (Hc_le_of_fun P Prod.snd (fun t => t.2 ∘ (0 : Fin (n+1)).succAbove)
        Prod.fst (fun v _ => fill 0 v) (fun t ht => (fill_back 0 t.2 (law_support p t ht)).symm)).trans_eq e
    · exact e.symm.le.trans (Hc_le_of_fun P _ Prod.snd Prod.fst
        (fun v _ => v ∘ (0 : Fin (n+1)).succAbove) (fun _ _ => rfl))
  · haveI : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,hji⟩ := exists_ne i
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hji.symm
    exact congrFun (congrArg Prod.snd (eh j)) l

open Lean in
run_cmd do
  for decl in [``omit_uniform, ``bits_base, ``parity_base] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end Parity
end
end InfoTheory.PaperProofs.Dmbc
