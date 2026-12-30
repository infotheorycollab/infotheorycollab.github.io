module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Duality
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Price averaging for a demand with any support

The permutations need preserve recoveries only at active objects. We sum
over the finite set of such relabelings and cancel its positive cardinality.
This works even for the zero demand and for strata with empty orbits.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  {G : I → X → ZMod 2} {a : I → ℝ}

abbrev Relabel (I X : Type) := Equiv.Perm I × Equiv.Perm X

def Auto (G : I → X → ZMod 2) (a : I → ℝ) (g : Relabel I X) : Prop :=
  (∀ i, a (g.1 i) = a i) ∧ ∀ i, a i ≠ 0 → ∀ R, Recover G i R →
    Recover G (g.1 i) (R.image g.2)

def Invariant (G : I → X → ZMod 2) (a : I → ℝ) (w : X → ℝ) : Prop :=
  ∀ g, Auto G a g → ∀ x, w (g.2 x) = w x

omit [Fintype I] [Fintype X] in
theorem auto_id (G : I → X → ZMod 2) (a : I → ℝ) : Auto G a 1 := by
  refine ⟨fun _ => rfl, fun i _ R h => ?_⟩
  change Recover G i (R.image id)
  rwa [image_id]

omit [Fintype I] [Fintype X] in
theorem Auto.mul {g h : Relabel I X} (hg : Auto G a g) (hh : Auto G a h) :
    Auto G a (g * h) := by
  refine ⟨fun i => (hg.1 _).trans (hh.1 i), ?_⟩
  intro i hi R hR
  have he := hg.2 _ (show a (h.1 i) ≠ 0 by rwa [hh.1]) _ (hh.2 i hi R hR)
  rw [image_image] at he
  exact he

open Classical in
noncomputable def actions (G : I → X → ZMod 2) (a : I → ℝ) :=
  univ.filter (Auto G a)

theorem mem_actions {g : Relabel I X} : g ∈ actions G a ↔ Auto G a g := by
  simp [actions]

theorem invariant_sum (G : I → X → ZMod 2) (a : I → ℝ) (w : X → ℝ) :
    Invariant G a (fun x => ∑ g ∈ actions G a, w (g.2 x)) := by
  intro h hh x
  have hinj : Function.Injective (fun g : Relabel I X => g * h) :=
    fun _ _ he => mul_right_cancel he
  have he : (actions G a).image (fun g => g * h) = actions G a := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ hinj])
    intro g hg
    obtain ⟨g,hmem,rfl⟩ := mem_image.mp hg
    exact mem_actions.mpr ((mem_actions.mp hmem).mul hh)
  exact (sum_image (f := fun g : Relabel I X => w (g.2 x)) hinj.injOn).symm.trans
    (congrArg (fun T : Finset (Relabel I X) => ∑ g ∈ T, w (g.2 x)) he)

theorem symmetric_duality (hg : Recoverable G) (ha : ∀ i, 0 ≤ a i) :
    Serves G (fun _ => 1) a ↔
      ∀ w p, (∀ x, 0 ≤ w x) → Invariant G a w → Dual G w p →
        ∑ i, p i * a i ≤ ∑ x, w x := by
  constructor
  · intro h w p hw _ hp
    simpa using hp.bound hw h
  intro h
  refine (lp_duality hg).mpr ⟨ha,?_⟩
  intro w p hw hp
  let H := actions G a
  let W (x : X) := ∑ g ∈ H, w (g.2 x)
  let P (i : I) := if a i = 0 then 0 else ∑ g ∈ H, p (g.1 i)
  have hW (x) : 0 ≤ W x := sum_nonneg fun _ _ => hw _
  have hP : Dual G W P := by
    intro i R hR
    by_cases hi : a i = 0
    · simpa [P, hi] using (sum_nonneg (s := R) (fun x _ => hW x))
    simp only [P, ite_eq_right hi, W]
    rw [sum_comm (s := R)]
    refine sum_le_sum fun g hg' => ?_
    have hh := hp _ _ ((mem_actions.mp hg').2 i hi R hR)
    rwa [sum_image g.2.injective.injOn] at hh
  have hle := h W P hW (invariant_sum G a w) hP
  have hs : ∑ i, P i * a i = (H.card : ℝ) * ∑ i, p i * a i := by
    have term (i : I) : P i * a i = ∑ g ∈ H, p (g.1 i) * a (g.1 i) := by
      have he : P i * a i = ∑ g ∈ H, p (g.1 i) * a i := by
        by_cases hi : a i = 0 <;> simp [P,hi,sum_mul]
      rw [he]
      exact sum_congr rfl fun g hg' => by rw [(mem_actions.mp hg').1]
    simp_rw [term]
    rw [sum_comm]
    exact (sum_congr rfl (fun g _ => Equiv.sum_comp g.1 (fun i => p i * a i))).trans
      (by rw [sum_const, nsmul_eq_mul])
  have ht : ∑ x, W x = (H.card : ℝ) * ∑ x, w x := by
    unfold W
    rw [sum_comm]
    exact (sum_congr rfl (fun g _ => Equiv.sum_comp g.2 w)).trans (by rw [sum_const,nsmul_eq_mul])
  rw [hs,ht] at hle
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1, mem_actions.mpr (auto_id G a)⟩)
  simpa using le_of_mul_le_mul_left hle hpos

theorem peak_test (hg : Recoverable G) {i : I} {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ w : X → ℝ, (∀ x, 0 ≤ w x) → Invariant G (request i z) w →
      ∀ b : ℝ, (∀ R, Recover G i R → b ≤ ∑ x ∈ R, w x) → b * z ≤ ∑ x, w x) :
    z ∈ Peaks G (fun _ => 1) i := by
  apply (symmetric_duality hg (a := request i z) (fun j => by
    by_cases he : j = i <;> simp [request, he, hz])).mpr
  intro w p hw hW hp
  simpa [request, mul_ite] using h w hw hW (p i) (hp i)

theorem peak_bound {i : I} {z : ℝ} (hz : z ∈ Peaks G (fun _ => 1) i)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (b : ℝ)
    (h : ∀ R, Recover G i R → b ≤ ∑ x ∈ R, w x) : b * z ≤ ∑ x, w x := by
  have hdual : Dual G w (request i b) := by
    intro j R hR
    by_cases hj : j = i
    · subst j
      simpa [request] using h R hR
    · rw [request, ite_eq_right hj]
      exact sum_nonneg fun x _ => hw x
  simpa [request, ite_mul, mul_ite] using hdual.bound hw
    (show Serves G _ (request i z) from hz)

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
