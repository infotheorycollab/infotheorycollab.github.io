import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DepthGrid

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β : Type} [Fintype Ω]

def av (g : Ω → ℝ) : ℝ := (∑ w, g w) / Fintype.card Ω

lemma av_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => h w)) (by positivity)

lemma av_pos {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ av f :=
  div_nonneg (Finset.sum_nonneg fun w _ => h w) (by positivity)

lemma av_const [Nonempty Ω] (r : ℝ) : av (fun _ : Ω => r) = r := by
  simp only [av,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

lemma av_add (f g : Ω → ℝ) : av (fun w => f w + g w) = av f + av g := by
  rw [av,av,av,Finset.sum_add_distrib,add_div]

lemma av_sub (f g : Ω → ℝ) : av (fun w => f w - g w) = av f - av g := by
  rw [av,av,av,Finset.sum_sub_distrib,sub_div]

lemma av_mul (c : ℝ) (f : Ω → ℝ) : av (fun w => c * f w) = c * av f := by
  rw [av,av,← Finset.mul_sum,mul_div_assoc]

lemma av_sum (S : Finset α) (f : Ω → α → ℝ) :
    av (fun w => ∑ i ∈ S, f w i) = ∑ i ∈ S, av (fun w => f w i) := by
  simp only [av,← Finset.sum_div]; rw [Finset.sum_comm]

def pair (u : Ω → α) (v : Ω → β) : Ω → α × β := fun w => (u w,v w)

def cell (u : Ω → α) (w : Ω) := Finset.univ.filter (fun x => u x = u w)
def size (u : Ω → α) (w : Ω) := ((cell u w).card:ℝ)
def z (u : Ω → α) (v : Ω → β) (w : Ω) := log (size u w) - log (size (pair u v) w)
def trivObs (_ : Ω) := ()

@[simp] lemma mem_cell {u : Ω → α} {w x : Ω} : x ∈ cell u w ↔ u x = u w := by simp [cell]

lemma size_pos (u : Ω → α) (w : Ω) : 0 < size u w := by
  have : 0 < (cell u w).card := Finset.card_pos.mpr ⟨w,mem_cell.mpr rfl⟩
  unfold size; exact_mod_cast this

lemma size_eq {u : Ω → α} {v : Ω → β} (w : Ω)
    (h : ∀ x, u x = u w ↔ v x = v w) : size u w = size v w := by
  have he : cell u w = cell v w := by ext x; simp [h]
  rw [size,size,he]

lemma size_le {u : Ω → α} {v : Ω → β} (w : Ω)
    (h : ∀ x, u x = u w → v x = v w) : size u w ≤ size v w := by
  exact Nat.cast_le.mpr (Finset.card_le_card (fun x hx => mem_cell.mpr (h x (mem_cell.mp hx))))

lemma z_pos (u : Ω → α) (v : Ω → β) (w : Ω) : 0 ≤ z u v w :=
  sub_nonneg.mpr (log_le_log (size_pos _ _) (size_le _ (fun _ h => congrArg Prod.fst h)))

lemma z_pair {γ : Type} (u : Ω → α) (v : Ω → β) (r : Ω → γ) (w : Ω) :
    z u (pair v r) w = z u v w + z (pair u v) r w := by
  have he : size (pair u (pair v r)) w = size (pair (pair u v) r) w :=
    size_eq w (fun x => by simp [pair,and_assoc])
  unfold z; rw [he]; ring


open Lean in
run_cmd do
  for n in #[``av_mono, ``av_pos, ``av_const, ``av_add, ``av_sub, ``av_mul, ``av_sum, ``mem_cell, ``size_pos, ``size_eq, ``size_le, ``z_pos, ``z_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
