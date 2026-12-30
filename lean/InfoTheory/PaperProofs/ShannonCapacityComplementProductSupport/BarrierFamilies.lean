import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.UniversalBarrier
import Mathlib.Combinatorics.SimpleGraph.Maps
import Lean.Util.CollectAxioms

/-!
# The universal barrier on the two graph families up to isomorphism
-/

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

private def complementIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change Hᶜ.Adj (e u) (e v) ↔ Gᶜ.Adj u v
    simp only [SimpleGraph.compl_adj, e.injective.ne_iff, e.map_adj_iff]

private theorem theta_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : lovaszTheta G = lovaszTheta H :=
  le_antisymm
    (lovaszTheta_le_of_embedding e e.injective (fun _ _ h h' => h (e.map_adj_iff.mp h')))
    (lovaszTheta_le_of_embedding e.symm e.symm.injective
      (fun _ _ h h' => h (e.symm.map_adj_iff.mp h')))

private theorem transfer_universalHybridBounds {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (N : ℕ) (a : ℝ)
    (hTheta : lovaszTheta H * lovaszTheta Hᶜ = (N : ℝ))
    (h : UniversalHybridBounds H N a) : UniversalHybridBounds G N a := by
  letI : Nonempty W := ⟨e (Classical.arbitrary V)⟩
  have hIndep : indepNumber G = indepNumber H :=
    le_antisymm
      (indepNumber_le_of_injective e e.injective fun _ _ => e.map_adj_iff.mp)
      (indepNumber_le_of_injective e.symm e.symm.injective fun _ _ => e.symm.map_adj_iff.mp)
  have hCompl := theta_eq_of_iso (complementIso e)
  exact universalHybridBounds_of_log_product G N a
    (by rw [theta_eq_of_iso e, hCompl]; exact hTheta)
    (by rw [hIndep, hCompl]; exact h.1)

/-- The two classes of Theorem 1 consist of graph isomorphism classes of the canonical layers. -/
def IsJohnsonOrHamming {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ (r k : ℕ) (D : Finset ℕ), 1 ≤ k ∧ 2 * k ≤ r ∧ D ⊆ Finset.Icc 1 k ∧
    Nonempty (G ≃g johnsonGraph r k D)) ∨
  (∃ (k q : ℕ) (D : Finset ℕ), 1 ≤ k ∧ 2 ≤ q ∧ D ⊆ Finset.Icc 1 k ∧
    Nonempty (G ≃g hammingGraph k q D))

/-- Both product and both ratio inequalities hold uniformly on the union of the two graph
families, with the common threshold measured by the order of the input graph. -/
theorem universal_barrier_families (hSDP : HammingSchemeSDP) (hLovasz : LovaszComplementBounds)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      IsJohnsonOrHamming G → N₀ ≤ Fintype.card V →
      UniversalHybridBounds G (Fintype.card V)
        (((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) * T3 (Fintype.card V)) := by
  obtain ⟨N₁, hj⟩ := universal_barrier_johnson_complete hSDP hLovasz ε hε
  obtain ⟨N₂, hh⟩ := universal_barrier_hamming_complete hSDP hLovasz ε hε
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro V _ G hG hN
  haveI : Nonempty V := Fintype.card_pos_iff.mp ((le_max_left 1 _).trans hN)
  have hN₁ := (le_max_left N₁ N₂).trans ((le_max_right 1 _).trans hN)
  have hN₂ := (le_max_right N₁ N₂).trans ((le_max_right 1 _).trans hN)
  rcases hG with ⟨r, k, D, hk, hr, _, ⟨e⟩⟩ | ⟨k, q, D, hk, hq, _, ⟨e⟩⟩
  · have hCard : Fintype.card V = Nat.choose r k :=
      (Fintype.card_congr e.toEquiv).trans (card_johnsonVertex r k)
    rw [hCard] at hN₁ ⊢
    exact transfer_universalHybridBounds e _ _ (hLovasz.johnson_vt r k D) (hj r k D hk hr hN₁)
  · have hCard : Fintype.card V = q ^ k := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hCard] at hN₂ ⊢
    exact transfer_universalHybridBounds e _ _ (by rw [Nat.cast_pow]; exact hLovasz.hamming_vt k q D)
      (hh k q D hk hq hN₂)

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  let decl := ``universal_barrier_families
  let axioms ← collectAxioms decl
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for {decl}: {axioms}"
