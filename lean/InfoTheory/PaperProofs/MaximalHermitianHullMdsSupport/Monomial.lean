module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Grs

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] [Fintype I] {a b : ℕ} {α β : I → Option F} {u v : I → F}

def Interpolates (α β : I → Option F) (a b : ℕ) (π : Equiv.Perm I) (r : I → F)
    (G : ℕ → F[X]) : Prop :=
  ∀ j ≤ a, (G j).natDegree ≤ b ∧
    ∀ i, point b (G j) (β i) = r i * point a (X^j) (α (π i))

theorem interpolation (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    best (grs α u a) (grs β v b) = finrank F (grs α u a) ↔
      ∃ π r G, (∀ i, r i ≠ 0) ∧ Interpolates α β a b π r G := by
  classical
  rw [ceiling]
  constructor
  · rintro ⟨π,s,hs,h⟩
    let r := fun i => s i*u (π i)/v i
    have hm : ∀ j : ℕ, ∃ g : F[X], j ≤ a → g.natDegree ≤ b ∧
        ∀ i, point b g (β i) = r i * point a (X^j) (α (π i)) := by
      intro j
      by_cases hj : j ≤ a
      · obtain ⟨g,hg,e⟩ := mem_grs.mp (h (encode α u a (X^j))
          ⟨X^j,lt_iff.mpr (by simpa using hj),rfl⟩)
        refine ⟨g,fun _ => ⟨hg,fun i => ?_⟩⟩
        have he : v i * point b g (β i) = s i * (u (π i) * point a (X^j) (α (π i))) := e i
        apply mul_left_cancel₀ (hv i)
        rw [he]
        unfold r
        field_simp [hv i]
      exact ⟨0,fun h => False.elim (hj h)⟩
    choose G hG using hm
    exact ⟨π,r,G,fun i => div_ne_zero (mul_ne_zero (hs i) (hu _)) (hv i),hG⟩
  · rintro ⟨π,r,G,hr,hG⟩
    let s := fun i => r i*v i/u (π i)
    have hs : ∀ i, s i ≠ 0 := fun i => div_ne_zero (mul_ne_zero (hr i) (hv i)) (hu _)
    refine ⟨π,s,hs,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    let T := (mono π s hs).toLinearMap.comp (encode α u a)
    change T f ∈ _
    have hd := lt_iff.mp hf
    rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd),map_sum]
    apply Submodule.sum_mem
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [C_mul',map_smul]
    apply Submodule.smul_mem
    refine mem_grs.mpr ⟨G j,(hG j hj').1,?_⟩
    intro i
    change v i * point b (G j) (β i) = s i * (u (π i) * point a (X^j) (α (π i)))
    rw [(hG j hj').2]
    unfold s
    field_simp [hu (π i)]

variable {π : Equiv.Perm I} {r : I → F} {G : ℕ → F[X]}

theorem Interpolates.ne (h : Interpolates α β a b π r G) (ha : Function.Injective α)
    (hr : ∀ i, r i ≠ 0) (hn : a < Fintype.card I) {j : ℕ} (hj : j ≤ a) : G j ≠ 0 := by
  intro hz
  apply (pow_ne_zero j (X_ne_zero (R := F)))
  apply point_unique (ha.comp π.injective) (T := univ) (by rwa [card_univ] : a < univ.card)
    (by simpa using hj)
  intro i _
  have he := (h j hj).2 i
  rw [hz] at he
  have hh : point b (0 : F[X]) (β i) = 0 := by cases β i <;> simp [point]
  exact (mul_eq_zero.mp (he.symm.trans hh)).resolve_left (hr i)

theorem Interpolates.recurrence (h : Interpolates α β a b π r G) (hb : Function.Injective β)
    (hn : b+b < Fintype.card I) {j : ℕ} (hj : j < a) : G 0 * G (j+1) = G 1 * G j := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h j (by omega)
  have h3 := h (j+1) hj
  apply sub_eq_zero.mp
  apply point_unique hb (T := univ) (by rwa [card_univ] : b+b < univ.card)
    (natDegree_sub_le _ _ |>.trans (max_le (natDegree_mul_le.trans (Nat.add_le_add h0.1 h3.1))
      (natDegree_mul_le.trans (Nat.add_le_add h1.1 h2.1))))
  intro i _
  have hs : ∀ f g : F[X], point (b+b) (f-g) (β i) =
      point (b+b) f (β i) - point (b+b) g (β i) := by
    intro f g
    cases β i <;> simp [point]
  rw [hs,point_mul h0.1 h3.1,point_mul h1.1 h2.1,h0.2,h3.2,h1.2,h2.2,
    point_X (by omega : 0 ≤ a),point_X hj,point_X (by omega : 1 ≤ a),point_X hj.le,
    show a-j = (a-(j+1))+1 by omega,show a-0 = (a-1)+1 by omega]
  rw [pow_succ (point 1 X (α (π i))) j]
  ring

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
