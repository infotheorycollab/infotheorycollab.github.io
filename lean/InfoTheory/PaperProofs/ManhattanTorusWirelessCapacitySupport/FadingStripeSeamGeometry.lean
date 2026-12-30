import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripeCoordinates

/-! The non-wrapping interior of a stripe rectangle on a larger square torus. -/

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {k m : ℕ} [NeZero k] [NeZero m]

abbrev FadingStripeRectangle := FadingStripeVertex (ZMod k) (ZMod m)
abbrev FadingStripeRectangleBond := FadingStripeBond (ZMod k) (ZMod m)

def stripeSeamColumn (v : FadingStripeRectangle (k := k) (m := m)) : ℕ := v.1.val + 4*v.2.1.val

theorem stripeSeamColumn_lt (v : FadingStripeRectangle (k := k) (m := m)) : stripeSeamColumn v < 4*k := by
  have hb := (v.2.1 : ZMod k).val_lt
  have hc := v.1.isLt
  unfold stripeSeamColumn
  omega

private theorem stripeSeamIndex_injective : Function.Injective
    (fun v : FadingStripeRectangle (k := k) (m := m) => (stripeSeamColumn v, v.2.2)) := by
  rintro ⟨c,b,y⟩ ⟨d,a,z⟩ h
  have hcol := congrArg Prod.fst h
  change c.val + 4*b.val = d.val + 4*a.val at hcol
  have hc := c.isLt
  have hd := d.isLt
  have h₁ : c = d := Fin.ext (by omega)
  have h₂ : b = a := ZMod.val_injective k (by omega)
  have h₃ : y = z := congrArg (Prod.snd : ℕ × ZMod m → ZMod m) h
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

def stripeSeamEmbed (hwidth : 4*k ≤ m) : FadingStripeRectangle (k := k) (m := m) ↪ FadingTorusVertex m :=
  ⟨fun v => ((stripeSeamColumn v : ZMod m), v.2.2), by
    intro v w h
    have hval := congrArg ZMod.val (congrArg Prod.fst h)
    rw [ZMod.val_natCast_of_lt ((stripeSeamColumn_lt v).trans_le hwidth),
      ZMod.val_natCast_of_lt ((stripeSeamColumn_lt w).trans_le hwidth)] at hval
    have hrow : v.2.2 = w.2.2 := congrArg (Prod.snd : ZMod m × ZMod m → ZMod m) h
    exact stripeSeamIndex_injective (Prod.ext hval hrow)⟩

def stripeSeamBondEmbed (hwidth : 4*k ≤ m) : FadingStripeRectangleBond (k := k) (m := m) ↪ FadingTorusBond m :=
  (Function.Embedding.refl Bool).prodMap (stripeSeamEmbed hwidth)

theorem stripeSeamColumn_east (v : FadingStripeRectangle (k := k) (m := m)) (hv : stripeSeamColumn v + 1 < 4*k) :
    stripeSeamColumn (stripeEast (fadingCyclicNext k) v) = stripeSeamColumn v+1 := by
  rcases v with ⟨c,b,y⟩
  have hb : (b+1).val = (b.val+1)%k := by rw [ZMod.val_add, ← Nat.cast_one, ZMod.val_natCast, Nat.add_mod_mod]
  fin_cases c
  · change 1+4*b.val = 0+4*b.val+1
    omega
  · change 2+4*b.val = 1+4*b.val+1
    omega
  · change 3+4*b.val = 2+4*b.val+1
    omega
  · change 3+4*b.val+1 < 4*k at hv
    change 0+4*(b+1).val = 3+4*b.val+1
    rw [hb, Nat.mod_eq_of_lt (by omega : b.val + 1 < k)]
    omega

def stripeSeamRetain (v : FadingStripeRectangle (k := k) (m := m)) : Prop :=
  0 < stripeSeamColumn v ∧ stripeSeamColumn v+2 < 4*k

theorem stripeSeamRetain_sender (v : FadingStripeRectangle (k := k) (m := m)) (h : stripeSeamRetain v) :
    stripeSeamColumn (fadingStripeSender (fadingCyclicNext k) v)+1 < 4*k := by
  by_cases hv : v.1 = 3
  · rw [fadingStripeSender, ite_eq_left hv, stripeSeamColumn_east v (by have := h.2; omega)]
    exact h.2
  · rw [fadingStripeSender, ite_eq_right hv]
    have hh := h.2
    omega

theorem stripeSeamRetain_receiver (v : FadingStripeRectangle (k := k) (m := m)) (h : stripeSeamRetain v) :
    stripeSeamColumn (fadingStripeReceiver (fadingCyclicNext k) v)+1 < 4*k := by
  by_cases hv : v.1 = 3
  · rw [fadingStripeReceiver, ite_eq_left hv]
    have hh := h.2
    omega
  · rw [fadingStripeReceiver, ite_eq_right hv, stripeSeamColumn_east v (by have := h.2; omega)]
    exact h.2

private theorem stripeSeamEmbed_east (hwidth : 4*k ≤ m) (v : FadingStripeRectangle (k := k) (m := m))
    (hv : stripeSeamColumn v+1 < 4*k) :
    stripeSeamEmbed hwidth (stripeEast (fadingCyclicNext k) v) =
      ((stripeSeamEmbed hwidth v).1+1, (stripeSeamEmbed hwidth v).2) := by
  apply Prod.ext
  · change (stripeSeamColumn (stripeEast (fadingCyclicNext k) v) : ZMod m) = (stripeSeamColumn v : ZMod m)+1
    rw [stripeSeamColumn_east v hv, Nat.cast_add, Nat.cast_one]
  · rfl

private theorem stripeSeamEmbed_north (hwidth : 4*k ≤ m) (v : FadingStripeRectangle (k := k) (m := m)) :
    stripeSeamEmbed hwidth (stripeNorth (fadingCyclicNext m) v) =
      ((stripeSeamEmbed hwidth v).1, (stripeSeamEmbed hwidth v).2+1) := rfl

theorem stripeSeam_adj_iff (hm : 2 ≤ m) (hwidth : 4*k ≤ m) (hrow : ∀ y, fadingCyclicNext m y ≠ y)
    (ω : FadingTorusBond m → Bool) (v w : FadingStripeRectangle (k := k) (m := m))
    (hv : stripeSeamColumn v+1 < 4*k) (hw : stripeSeamColumn w+1 < 4*k) :
    (fadingTorusGraph hm ω).Adj (stripeSeamEmbed hwidth v) (stripeSeamEmbed hwidth w) ↔
      (fadingStripeGraph (fadingCyclicNext k) (fadingCyclicNext m) hrow
        (fun x => ω (stripeSeamBondEmbed hwidth (false,x))) (fun x => ω (stripeSeamBondEmbed hwidth (true,x)))).Adj v w := by
  simp only [fadingTorusGraph, fadingStripeGraph, ← stripeSeamEmbed_east hwidth v hv, ← stripeSeamEmbed_east hwidth w hw,
    ← stripeSeamEmbed_north, EmbeddingLike.apply_eq_iff_eq]
  rfl

open Classical in
/-- At most three horizontal origins per row are omitted at the seam. -/
theorem stripeSeam_omitted_card_le :
    (Finset.univ.filter fun v : FadingStripeRectangle (k := k) (m := m) => ¬stripeSeamRetain v).card ≤ 3*m := by
  let omitted := Finset.univ.filter fun v : FadingStripeRectangle (k := k) (m := m) => ¬stripeSeamRetain v
  let columns : Finset ℕ := {0, 4*k-2, 4*k-1}
  let f := fun v : FadingStripeRectangle (k := k) (m := m) => (stripeSeamColumn v, v.2.2)
  have hi : Set.InjOn f (↑omitted : Set (FadingStripeRectangle (k := k) (m := m))) :=
    stripeSeamIndex_injective.injOn
  have hs : omitted.image f ⊆ columns ×ˢ (Finset.univ : Finset (ZMod m)) := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have hv' := (Finset.mem_filter.mp hv).2
    have hlt := stripeSeamColumn_lt v
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
    have hmemb : stripeSeamColumn v = 0 ∨ stripeSeamColumn v = 4*k-2 ∨ stripeSeamColumn v = 4*k-1 := by
      unfold stripeSeamRetain at hv'
      omega
    exact Finset.mem_product.mpr ⟨by simpa [columns] using hmemb, Finset.mem_univ _⟩
  rw [← Finset.card_image_of_injOn hi]
  apply (Finset.card_le_card hs).trans
  rw [Finset.card_product, Finset.card_univ, ZMod.card]
  have hc : columns.card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  exact Nat.mul_le_mul_right m hc

open Lean Elab Command in
run_cmd do
  for n in [``stripeSeam_adj_iff, ``stripeSeam_omitted_card_le, ``stripeSeamRetain_sender, ``stripeSeamRetain_receiver] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
