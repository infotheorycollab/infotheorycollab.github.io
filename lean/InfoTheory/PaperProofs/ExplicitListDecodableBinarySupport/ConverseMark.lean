import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseGrid

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {T I : Type} [Fintype T] [Fintype I] {p ε : ℝ} (G : Grid T p ε)

def eligible (bad : T → Prop) : Option T → Prop
  | none => True
  | some t => bad t

lemma first_exists (bad : T → Prop) :
    ∃ a, eligible bad a ∧ ∀ t, bad t → G.pt t ≤ G.point a := by
  let S := Finset.univ.filter (eligible bad)
  have hS : S.Nonempty := ⟨none,Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial⟩⟩
  obtain ⟨a,ha,h⟩ := S.exists_max_image G.point hS
  exact ⟨a,(Finset.mem_filter.mp ha).2,
    fun t ht => h (some t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

def mark (bad : T → Prop) := Classical.choose (first_exists G bad)

lemma mark_bad (bad : T → Prop) : eligible bad (mark G bad) :=
  (Classical.choose_spec (first_exists G bad)).1

lemma mark_survives (bad : T → Prop) {t : T} (h : G.point (mark G bad) < G.pt t) :
    ¬ bad t := fun e => h.not_ge ((Classical.choose_spec (first_exists G bad)).2 _ e)

lemma positive_point {a : Option T} (h : 0 < G.value a) : G.point a < c p := by
  apply lt_of_le_of_ne (G.point_mem a).2
  intro e
  cases a with
  | none => exact (c_maps G.hp).1.ne e
  | some t =>
    change G.pt t = c p at e
    simp [Grid.value,e,f_end G.hp] at h

/-- Per-block Abel estimate. The sentinel for a symbol that is never
unlikely has point zero and weight one. -/
lemma staircase (z : I → ℝ) (bad : I → T → Prop) {m E : ℝ} (hm : 0 ≤ m)
    (hE : 0 ≤ E) (he : 0 ≤ ε)
    (hc : ∀ t (S : Finset I), (∀ i ∈ S, ¬ bad i t) → (∑ i ∈ S, z i) ≤ m*G.pt t+E) :
    (∑ i, z i * G.value (mark G (bad i))) ≤ m*depth p (Fintype.card I) + (E+m*ε) := by
  let a i := mark G (bad i)
  have hf (i : I) : G.point (a i) = 0 ∨ G.value (a i) = f p (G.point (a i)) := by
    cases a i with
    | none => exact .inl rfl
    | some t => exact .inr rfl
  have h' (i : I) (_ : i ∈ Finset.univ) (hw : 0 < G.value (a i))
      (S : Finset I) (_ : S ⊆ Finset.univ) (hs : ∀ j ∈ S, G.value (a i) ≤ G.value (a j)) :
      (∑ j ∈ S, z j) ≤ m*G.point (a i)+(E+m*ε) := by
    obtain ⟨t,h₁,h₂⟩ := G.next _ ⟨(G.point_mem (a i)).1,positive_point G hw⟩
    have h := hc t S (fun j hj => mark_survives G _
      ((G.point_order _ _ (hs j hj)).trans_lt h₁))
    linarith [mul_le_mul_of_nonneg_left h₂ hm]
  obtain ⟨x,v,hv,hx,hh⟩ := abel_step G.hp (fun i => G.point (a i))
    (fun i => G.value (a i)) z (fun i => G.point_mem _) (fun i => G.value_mem _) hf
    (fun _ _ => G.point_order _ _) hm (add_nonneg hE (mul_nonneg hm he)) Finset.univ h'
    (c_maps G.hp).1.le (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    (fun i _ => (G.point_mem _).2) (fun i _ => (G.value_mem _).1)
  rw [Finset.card_univ] at hv
  simp only [sub_zero,mul_zero,mul_one] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hv.le G.hp hx) hm) _)


open Lean in
run_cmd do
  for n in #[``first_exists, ``mark_bad, ``mark_survives, ``positive_point, ``staircase] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
