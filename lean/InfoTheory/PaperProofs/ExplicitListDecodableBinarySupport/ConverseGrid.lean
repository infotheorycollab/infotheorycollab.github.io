import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseAbel

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {p ε : ℝ} {T : Type}

structure Grid (T : Type) (p ε : ℝ) where
  hp : p ∈ Ioo (0:ℝ) (1/2)
  pt : T → ℝ
  bound : ∀ t, pt t ∈ Icc 0 (c p)
  next : ∀ x ∈ Ico (0:ℝ) (c p), ∃ t, x < pt t ∧ pt t ≤ x+ε

lemma grid_exists (hp : p ∈ Ioo (0:ℝ) (1/2)) (he : 0 < ε) :
    ∃ d, Nonempty (Grid (Fin d) p ε) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (c p/ε)
  let pt := fun i : Fin (d+1) => min (c p) (i.val*ε)
  refine ⟨d+1,⟨⟨hp,pt,fun i => ⟨le_min (c_maps hp).1.le (by positivity),min_le_left _ _⟩,?_⟩⟩⟩
  rintro x ⟨hx,hc⟩
  have h₁ : (⌊x/ε⌋₊:ℝ) ≤ x/ε := Nat.floor_le (div_nonneg hx he.le)
  have h₂ : x/ε < (⌊x/ε⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : ⌊x/ε⌋₊ < d := by
    exact_mod_cast h₁.trans_lt ((div_lt_div_of_pos_right hc he).trans hd)
  refine ⟨⟨⌊x/ε⌋₊+1,by omega⟩,lt_min hc ?_,min_le_of_right_le ?_⟩
  · simpa using (div_lt_iff₀ he).mp h₂
  · simp only [Nat.cast_add,Nat.cast_one]; linarith [(le_div_iff₀ he).mp h₁]

namespace Grid
variable (G : Grid T p ε)

def radius (t : T) := u (G.pt t)
def point : Option T → ℝ | none => 0 | some t => G.pt t
def value : Option T → ℝ | none => 1 | some t => f p (G.pt t)
def cost : Option T → ℝ | none => 0 | some t => G.radius t

lemma radius_mem (t : T) : G.radius t ∈ Ioc (0:ℝ) (1/2) :=
  ⟨u_pos ⟨(G.bound t).1,(G.bound t).2.trans_lt (c_maps G.hp).2⟩,
    (u_mem ⟨(G.bound t).1,(G.bound t).2.trans (c_maps G.hp).2.le⟩).2⟩

lemma cap (t : T) : c (G.radius t) = G.pt t :=
  c_u ⟨(G.bound t).1,(G.bound t).2.trans (c_maps G.hp).2.le⟩

lemma point_mem (a : Option T) : G.point a ∈ Icc 0 (c p) := by
  cases a with
  | none => exact ⟨le_rfl,(c_maps G.hp).1.le⟩
  | some t => exact G.bound t

lemma value_mem (a : Option T) : G.value a ∈ Icc (0:ℝ) 1 := by
  cases a with
  | none => exact ⟨zero_le_one,le_rfl⟩
  | some t =>
    change f p (G.pt t) ∈ _
    constructor
    · rw [← f_end G.hp]
      exact (f_strict G.hp).antitoneOn (G.bound t) ⟨(c_maps G.hp).1.le,le_rfl⟩ (G.bound t).2
    · exact sub_le_self _ (div_nonneg G.hp.1.le (G.radius_mem t).1.le)

lemma point_order (a b : Option T) (h : G.value a ≤ G.value b) :
    G.point b ≤ G.point a := by
  by_contra! e
  cases b with
  | none => exact e.not_ge (G.point_mem a).1
  | some t =>
    have hh := f_strict G.hp (G.point_mem a) (G.bound t) e
    cases a with
    | some r => exact hh.not_ge h
    | none => exact h.not_gt (sub_lt_self _ (div_pos G.hp.1 (G.radius_mem t).1))

lemma charge (a : Option T) : (1-G.value a)*G.cost a ≤ p := by
  cases a with
  | none => simpa [cost] using G.hp.1.le
  | some t =>
    simp only [value,cost,f,sub_sub_cancel]
    exact (div_mul_cancel₀ _ (G.radius_mem t).1.ne').le

end Grid


open Lean in
run_cmd do
  for n in #[``grid_exists, ``Grid.radius_mem, ``Grid.cap, ``Grid.point_mem, ``Grid.value_mem, ``Grid.point_order, ``Grid.charge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
