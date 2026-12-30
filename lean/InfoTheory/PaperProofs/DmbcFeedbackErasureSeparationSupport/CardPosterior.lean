import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardParity

/-! The posterior as a finite-valued conditional sufficient statistic. -/
namespace InfoTheory.PaperProofs.Dmbc.Pair
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Ω Z X U V : Type} [Fintype Ω] [Fintype Z] [Fintype X] [Fintype U] [Fintype V]

theorem hc_function (P : ProbDist Ω) (x : Ω → X) (z : Ω → Z) (u : Ω → U)
    (g : X → Z → U) (hg : ∀ w, P.pmf w ≠ 0 → u w = g (x w) (z w)) :
    Hc P x z - Hc P x (fun w => (u w,z w)) = Hc P u z := by
  have he : Hc P (fun w => (x w,u w)) z = Hc P x z :=
    le_antisymm (Hc_le_of_fun P _ _ _ (fun a b => (a,g a b))
      (fun w h => by rw [hg w h]))
      (Hc_le_of_fun P _ _ _ (fun t _ => t.1) (fun _ _ => rfl))
  rw [Hc_chain] at he
  linarith

variable [Nonempty V]

def joint (P : ProbDist Ω) (z : Ω → Z) (x : Ω → X) (y : Ω → V) :=
  P.map (fun w => ((x w,z w),y w))

def posterior (Q : ProbDist ((X × Z) × V)) (a : X × Z) : Set.range (row Q) :=
  ⟨row Q a, Set.mem_range_self _⟩

def stat (P : ProbDist Ω) (z : Ω → Z) (x : Ω → X) (y : Ω → V) (w : Ω) :=
  posterior (joint P z x y) (x w,z w)

theorem statistic_sufficient (P : ProbDist Ω) (z : Ω → Z) (x : Ω → X) (y : Ω → V) :
    Hc P y (fun w => (stat P z x y w,z w)) = Hc P y (fun w => (x w,z w)) := by
  let Q := joint P z x y
  let g (a : X × Z) := (posterior Q a,a.2)
  let L (b : Set.range (row Q) × Z) := b.1.val
  have h := map_extend Q.fst (row Q) g (fun _ => id) L (fun a => map_id' _)
  rw [extend_row] at h
  have he := condEntropy_extend (Q.fst.map g) L
  rw [← h, map_comp_eq, Solutions.WiretapWithFeedbackCapacitySupport.sum_map] at he
  have he' := condEntropy_extend Q.fst (row Q)
  rw [extend_row] at he'
  have e : condEntropy (Q.map (fun t => (t.2,g t.1))) = condEntropy (Q.map Prod.swap) :=
    he.trans he'.symm
  unfold Q joint at e
  rw [map_comp_eq,map_comp_eq] at e
  exact e

theorem statistic_bound (P : ProbDist Ω) (z : Ω → Z) (x : Ω → X) (y : Ω → V) :
    Hc P (stat P z x y) z ≤ Hc P x z :=
  Hc_le_of_fun P _ _ _ (fun a b => posterior (joint P z x y) (a,b)) (fun _ _ => rfl)

variable {Y : Bool → Type} [∀ i, Fintype (Y i)] (μ : ProbDist (Z × X))
  (f : ∀ i, X → Y i)

def entropy (i : Bool) := Hc μ (fun t => f i t.2) Prod.fst

def J := T (base μ f)

theorem base_pair : base μ f = (Hc μ Prod.snd Prod.fst,entropy μ f) := by
  have h := base_eq μ Prod.fst Prod.snd f
  rw [map_identity] at h
  exact h

theorem J_eq : J μ f = entropy μ f false + entropy μ f true - Hc μ Prod.snd Prod.fst := by
  simp [J,T,base_pair,Fintype.sum_bool,add_comm]

def Recover := Function.Injective (fun x => (f false x,f true x))

theorem pair_hc (hf : Recover f) (P : ProbDist Ω) (x : Ω → X) (z : Ω → Z)
    (i : Bool) :
    Hc P x z = Hc P (fun w => (f (!i) (x w),f i (x w))) z := by
  have he : Function.Injective (fun t => (f (!i) t,f i t)) := by
    cases i
    · exact (Equiv.prodComm _ _).injective.comp hf
    · exact hf
  have : Nonempty Ω := by by_contra! h; simpa using P.sum_one
  have : Nonempty X := Nonempty.map x inferInstance
  exact le_antisymm (Hc_le_of_fun P _ _ _ (fun t _ => Function.invFun _ t)
      (fun w _ => (Function.leftInverse_invFun he (x w)).symm))
    (Hc_le_of_fun P _ _ _ (fun t _ => (f (!i) t,f i t)) (fun _ _ => rfl))

theorem pair_hc_le (hf : Recover f) (P : ProbDist Ω) (x : Ω → X) (z : Ω → Z) :
    Hc P x z ≤ Hc P (fun w => f false (x w)) z + Hc P (fun w => f true (x w)) z := by
  rw [pair_hc f hf P x z true,Hc_chain]
  exact add_le_add_left (Hc_drop _ _ _ _ Prod.snd (fun _ _ => rfl)) _

theorem pair_bounds (hf : Recover f) {a} (ha : a ∈ tuples μ f) :
    (∀ i, 0 ≤ a.2 i ∧ a.2 i ≤ a.1) ∧ T a ≤ J μ f := by
  obtain ⟨U,inst,P,hP,hg,hx,hi⟩ := tuple_repr _ _ ha
  refine ⟨hg,?_⟩
  have he := pair_hc_le f hf P (fun t => t.1.2) (fun t => (t.2,t.1.1))
  rw [← hx, ← hi, ← hi] at he
  simp only [J,T,Fintype.sum_bool]
  linarith
variable [∀ i, Nonempty (Y i)]

def t (i : Bool) := Hc μ (stat μ Prod.fst (fun w => f i w.2) (fun w => f (!i) w.2)) Prod.fst

def endpt (i : Bool) : ℝ × (Bool → ℝ) :=
  (t μ f i, fun b => if b = i then t μ f i else J μ f)

theorem endpt_mem (hf : Recover f) (i : Bool) : endpt μ f i ∈ tuples μ f := by
  let x (w : Z × X) := f i w.2
  let y (w : Z × X) := f (!i) w.2
  let u := stat μ Prod.fst x y
  have h := hc_mem_tuples μ Prod.fst Prod.snd μ (map_identity _) u f
  have hs : Hc μ y Prod.fst - Hc μ y (fun w => (u w,w.1)) = J μ f := by
    rw [statistic_sufficient μ Prod.fst x y, J_eq, pair_hc f hf μ Prod.snd Prod.fst i,Hc_chain]
    unfold y x entropy
    cases i <;> ring!
  have he : Hc μ Prod.snd Prod.fst - Hc μ Prod.snd (fun w => (u w,w.1)) = t μ f i :=
    hc_function μ _ _ u (fun v z => posterior (joint μ Prod.fst x y) (f i v,z)) (fun _ _ => rfl)
  have hi : Hc μ x Prod.fst - Hc μ x (fun w => (u w,w.1)) = t μ f i :=
    hc_function μ _ _ u (fun v z => posterior (joint μ Prod.fst x y) (v,z)) (fun _ _ => rfl)
  rw [he] at h
  convert h using 1
  refine Prod.ext rfl ?_
  funext b
  by_cases hb : b = i
  · subst b
    exact (if_pos rfl).trans hi.symm
  · have hb' : b = !i := by cases i <;> cases b <;> simp_all only [Bool.not_false, Bool.not_true, not_true_eq_false]
    exact (if_neg hb).trans (by rw [hb']; exact hs.symm)

theorem endpt_bounds (hf : Recover f) (i : Bool) :
    J μ f ≤ t μ f i ∧ t μ f i ≤ entropy μ f i := by
  have h := ((pair_bounds μ f hf (endpt_mem μ f hf i)).1 (!i)).2
  exact ⟨by simpa [endpt] using h, statistic_bound _ _ _ _⟩

open Lean in
run_cmd do
  for decl in [``statistic_sufficient, ``pair_bounds, ``endpt_mem, ``endpt_bounds] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Pair
