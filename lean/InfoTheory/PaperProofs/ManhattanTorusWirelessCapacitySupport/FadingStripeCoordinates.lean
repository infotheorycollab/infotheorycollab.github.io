import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingStripeTorus
import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingTorusGeometry

/-! The striped coordinates are the standard square-torus bond model. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable (k : ℕ) [NeZero k]

private def stripeColumn : (Fin 4 × ZMod k) ≃ ZMod (4*k) :=
  (Equiv.prodComm _ _).trans <| (Equiv.prodCongr (ZMod.finEquiv k).symm.toEquiv (Equiv.refl _)).trans <|
    finProdFinEquiv.trans <| (finCongr (Nat.mul_comm k 4)).trans (ZMod.finEquiv (4*k)).toEquiv

private theorem stripeColumn_val (c : Fin 4) (b : ZMod k) :
    (stripeColumn k (c,b)).val = c.val + 4*b.val := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl

private theorem stripeColumn_as_natCast (c : Fin 4) (b : ZMod k) :
    stripeColumn k (c,b) = ((c.val + 4*b.val : ℕ) : ZMod (4*k)) := by
  rw [← stripeColumn_val k c b, ZMod.natCast_zmod_val]

def fadingStripeCoordinateEquiv : FadingStripedTorusVertex k ≃ FadingTorusVertex (4*k) :=
  (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (stripeColumn k) (Equiv.refl _))

private theorem stripeCarry_cast (n : ℕ) : (4 : ZMod (4*k)) * ((n % k : ℕ) : ZMod (4*k)) =
    4 * (n : ZMod (4*k)) := by
  have hzero : (4 : ZMod (4*k)) * (k : ZMod (4*k)) = 0 := by
    exact_mod_cast ZMod.natCast_self (4*k)
  calc
    _ = (4 : ZMod (4*k)) * ((n%k : ℕ) : ZMod (4*k)) +
        (4 * (k : ZMod (4*k))) * ((n/k : ℕ) : ZMod (4*k)) := by rw [hzero, zero_mul, add_zero]
    _ = (4 : ZMod (4*k)) * ((n%k + k*(n/k) : ℕ) : ZMod (4*k)) := by push_cast; ring
    _ = _ := by rw [Nat.mod_add_div]

theorem fadingStripeCoordinate_east (v : FadingStripedTorusVertex k) :
    fadingStripeCoordinateEquiv k (stripeEast (fadingCyclicNext k) v) =
      ((fadingStripeCoordinateEquiv k v).1+1, (fadingStripeCoordinateEquiv k v).2) := by
  rcases v with ⟨c,b,y⟩
  have hcarry : (b+1).val = (b.val+1)%k := by
    rw [ZMod.val_add, ← Nat.cast_one, ZMod.val_natCast, Nat.add_mod_mod]
  apply Prod.ext
  · change stripeColumn k (c+1, if c = 3 then b+1 else b) = stripeColumn k (c,b)+1
    simp only [stripeColumn_as_natCast]
    fin_cases c <;> norm_num [hcarry] <;> push_cast <;>
      first | (ring; done) | (rw [stripeCarry_cast]; push_cast; simp only [ZMod.natCast_val]; ring)
  · rfl

theorem fadingStripeCoordinate_north (v : FadingStripedTorusVertex k) :
    fadingStripeCoordinateEquiv k (stripeNorth (fadingCyclicNext (4*k)) v) =
      ((fadingStripeCoordinateEquiv k v).1, (fadingStripeCoordinateEquiv k v).2+1) := rfl

def fadingStripeBondEquiv : FadingStripedTorusBond k ≃ FadingTorusBond (4*k) :=
  Equiv.prodCongr (Equiv.refl _) (fadingStripeCoordinateEquiv k)

private theorem stripeMatching_transport_le {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    collisionMatchingNumber G ≤ collisionMatchingNumber H := by
  classical
  obtain ⟨S, hS, hc⟩ := collisionMatchingNumber_attained G
  let target := fun v => if hv : v ∈ S.senders then e (S.partner ⟨v,hv⟩).1 else e v
  rw [← hc]
  apply collisionMatchingNumber_ge_of_active_links H S.senders e target
  · intro v hv
    simpa only [target, dite_eq_left hv] using e.map_adj_iff.mpr (S.adjacent ⟨v,hv⟩)
  · intro i hi j hj h
    simp only [target, dite_eq_left hj] at h
    exact Finset.disjoint_left.mp S.disjoint hi ((e.injective h).symm ▸ (S.partner ⟨j,hj⟩).2)
  · intro i hi j hj h
    simp only [target, dite_eq_left hj] at h
    exact congrArg Subtype.val (S.partner.injective (hS ⟨i,hi⟩ (S.partner ⟨j,hj⟩) (e.map_adj_iff.mp h)))

private theorem stripeMatching_transport {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    collisionMatchingNumber G = collisionMatchingNumber H :=
  le_antisymm (stripeMatching_transport_le e) (stripeMatching_transport_le e.symm)

private def fadingStripeGraphIso (ω : FadingTorusBond (4*k) → Bool) :
    fadingStripedTorusGraph k (ω ∘ fadingStripeBondEquiv k) ≃g fadingTorusGraph
      (by have hk := Nat.pos_of_ne_zero (NeZero.ne k); omega : 2 ≤ 4*k) ω where
  toEquiv := fadingStripeCoordinateEquiv k
  map_rel_iff' := by
    intro a b
    change ((fadingStripeCoordinateEquiv k a).1+1, (fadingStripeCoordinateEquiv k a).2) =
        fadingStripeCoordinateEquiv k b ∧ ω (false, fadingStripeCoordinateEquiv k a) = true ∨ _ ↔ _
    simp only [fadingStripedTorusGraph, fadingStripeGraph, ← fadingStripeCoordinate_east,
      ← fadingStripeCoordinate_north, EmbeddingLike.apply_eq_iff_eq, Function.comp_apply,
      fadingStripeBondEquiv, Equiv.prodCongr_apply]
    rfl

/-- In standard modular coordinates the all-row stripe policy gives the
same expected matching lower bound. -/
theorem fadingTorusStripe_expected_lower (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    fadingStripeBound p ≤ (fadingExpectation (fadingBondMass p) (fun ω =>
      (collisionMatchingNumber (fadingTorusGraph
        (by have hk := Nat.pos_of_ne_zero (NeZero.ne k); omega : 2 ≤ 4*k) ω) : ℝ))) / ((4*k : ℕ) : ℝ)^2 := by
  let graph := fadingTorusGraph (by have hk := Nat.pos_of_ne_zero (NeZero.ne k); omega : 2 ≤ 4*k)
  have hmass (ω : FadingTorusBond (4*k) → Bool) : fadingBondMass p (ω ∘ fadingStripeBondEquiv k) = fadingBondMass p ω := by
    unfold fadingBondMass
    exact Fintype.prod_equiv (fadingStripeBondEquiv k) _ _ (fun _ => rfl)
  have hsum : fadingExpectation (fadingBondMass p) (fun ω => (collisionMatchingNumber (graph ω) : ℝ)) =
      fadingExpectation (fadingBondMass p) (fun ω => (collisionMatchingNumber (fadingStripedTorusGraph k ω) : ℝ)) := by
    unfold fadingExpectation
    exact Fintype.sum_equiv (Equiv.arrowCongr (fadingStripeBondEquiv k).symm (Equiv.refl Bool)) _ _ (fun ω => by
      change fadingBondMass p ω * (collisionMatchingNumber (graph ω) : ℝ) =
        fadingBondMass p (ω ∘ fadingStripeBondEquiv k) *
          (collisionMatchingNumber (fadingStripedTorusGraph k (ω ∘ fadingStripeBondEquiv k)) : ℝ)
      rw [hmass, stripeMatching_transport (fadingStripeGraphIso k ω)])
  change fadingStripeBound p ≤ (fadingExpectation (fadingBondMass p) (fun ω =>
    (collisionMatchingNumber (graph ω) : ℝ))) / ((4*k : ℕ) : ℝ)^2
  rw [hsum]
  exact fadingStripedTorus_expected_lower k p hp₀ hp₁

open Lean Elab Command in
run_cmd do
  for n in [``fadingStripeCoordinate_east, ``fadingStripeCoordinate_north, ``fadingTorusStripe_expected_lower] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
