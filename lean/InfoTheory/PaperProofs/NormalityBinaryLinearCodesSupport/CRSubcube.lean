import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.CRMain

/-!
# Completely regular codes: the case `g_R = 1`, `b_{R-1} = 1` gives a coordinate subcube

`IsSubcube C`: `C = {x : x_i = a_i for all i ∈ F}` for some `F` and `a`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- A coordinate subcube `{x : x_i = a_i, i ∈ F}`. -/
def IsSubcube (C : Set (Fin n → ZMod 2)) : Prop :=
  ∃ (F : Finset (Fin n)) (a : Fin n → ZMod 2), C = {x | ∀ i ∈ F, x i = a i}

/-- Mismatch set `{k : x_k ≠ y_k}`. -/
def mis (x y : Fin n → ZMod 2) : Finset (Fin n) := Finset.univ.filter fun k => x k ≠ y k

theorem card_mis (x y : Fin n → ZMod 2) : (mis x y).card = hammingDistVec x y := rfl

theorem mem_mis {x y : Fin n → ZMod 2} {k : Fin n} : k ∈ mis x y ↔ x k ≠ y k := by
  simp [mis]

theorem ind_insert' {T : Finset (Fin n)} {a : Fin n} (ha : a ∉ T) :
    (ind (insert a T) : Fin n → ZMod 2) = ind T + ind {a} := by
  funext k
  simp only [ind, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases hk : k = a
  · subst hk; simp [ha]
  · simp [hk]

theorem rho_le_rho_add {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) (x u : Fin n → ZMod 2) :
    rho C u ≤ rho C x + hammingDistVec u x := by
  obtain ⟨c, hc⟩ := near_nonempty hC x
  have := dist_triangle u x c
  have := rho_le_dist (C := C) (x := u) (mem_near.1 hc).1
  have := (mem_near.1 hc).2
  omega

section
variable {C : Set (Fin n → ZMod 2)} (hC : C.Nonempty) (hCR : IsCR C)
  (h1 : ∀ x, (near C x).card = 1)
  (hb1 : ∀ v, rho C v + 1 = covR C → (up C v).card ≤ 1)
include hC hCR h1 hb1

/-- The exceptional set `E_c = {h : c + e_h ∉ C}`. -/
noncomputable def Ex (C : Set (Fin n → ZMod 2)) (c : Fin n → ZMod 2) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun h => c + ind {h} ∉ C

omit hC hCR h1 hb1 in
theorem mem_Ex {c : Fin n → ZMod 2} {h : Fin n} : h ∈ Ex C c ↔ c + ind {h} ∉ C := by
  classical
  unfold Ex; simp

/-- At an outer word, the agreement directions of its nearest codeword stay in `C`. -/
theorem shift_mem {u c : Fin n → ZMod 2} (hu : rho C u = covR C) (hc : c ∈ near C u)
    {h : Fin n} (huh : u h = c h) : c + ind {h} ∈ C := by
  have hu' := outer_stay hC h1 hu hc huh
  obtain ⟨c', hc'⟩ := near_nonempty hC (u + ind {h})
  -- mismatches of `(u, c)` are mismatches of `(u + e_h, c')`
  have hsub : mis u c ⊆ mis (u + ind {h}) c' := by
    intro i hi
    rw [mem_mis] at hi ⊢
    have hih : i ≠ h := fun e => hi (e ▸ huh)
    intro hagree
    have hstay := outer_stay hC h1 hu' hc' hagree
    obtain ⟨hv, -⟩ := mismatch_down hC hc hi
    have hup1 : i ∈ up C (u + ind {i}) := by rw [mem_up, add_add_cancel]; omega
    have hup2 : h ∈ up C (u + ind {i}) := by
      rw [mem_up, flip_flip_comm]; omega
    have : 2 ≤ (up C (u + ind {i})).card := by
      have : ({i, h} : Finset (Fin n)) ⊆ up C (u + ind {i}) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card this
      rwa [Finset.card_pair hih] at h2
    have := hb1 (u + ind {i}) (by omega)
    omega
  have hcard : (mis (u + ind {h}) c').card ≤ (mis u c).card := by
    rw [card_mis, card_mis, (mem_near.1 hc).2, (mem_near.1 hc').2, hu, hu']
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hc'eq : c' = c + ind {h} := by
    funext k
    by_cases hkh : k = h
    · subst hkh
      have : k ∉ mis (u + ind {k}) c' := by rw [← heq, mem_mis]; exact fun e => e huh
      rw [mem_mis, not_not, flip_apply_self] at this
      simp [← this, huh, ind]
    · have hk' : (u + ind {h}) k = u k := flip_apply_ne _ (Ne.symm hkh)
      have e1 : (c + ind {h}) k = c k := flip_apply_ne _ (Ne.symm hkh)
      rw [e1]
      by_cases hk : u k = c k
      · have : k ∉ mis (u + ind {h}) c' := by rw [← heq, mem_mis]; exact fun e => e hk
        rw [mem_mis, not_not, hk'] at this
        rw [← this, hk]
      · have : k ∈ mis (u + ind {h}) c' := by rw [← heq, mem_mis]; exact hk
        rw [mem_mis, hk'] at this
        rcases zmod2_cases (u k) with a | a <;> rcases zmod2_cases (c k) with b | b <;>
          rcases zmod2_cases (c' k) with d | d <;> simp_all
  exact hc'eq ▸ (mem_near.1 hc').1

/-- At an outer word with nearest codeword `c`, `E_c` is exactly the mismatch set. -/
theorem Ex_eq_mis {u c : Fin n → ZMod 2} (hu : rho C u = covR C) (hc : c ∈ near C u) :
    Ex C c = mis u c := by
  ext h
  rw [mem_Ex, mem_mis]
  constructor
  · intro hnot huh; exact hnot (shift_mem hC hCR h1 hb1 hu hc huh)
  · intro huh hmem
    have e := flip_diff hC (x := c) (c := u) (h := h) (Ne.symm huh)
    have := rho_le_dist (C := C) (x := u) hmem
    rw [hd_comm] at this
    have := (mem_near.1 hc).2
    rw [hd_comm] at this
    omega

/-- Every codeword is the nearest codeword of an outer word. -/
theorem exists_outer {c : Fin n → ZMod 2} (hc : c ∈ C) :
    ∃ u, rho C u = covR C ∧ c ∈ near C u :=
  walk_out hC hCR (fun y => c ∈ near C y) (fun y h hy hh => (near_up hC hh hy).1) c
    (by rw [near_of_mem hC hc]; exact Finset.mem_singleton_self c)

theorem card_Ex {c : Fin n → ZMod 2} (hc : c ∈ C) : (Ex C c).card = covR C := by
  obtain ⟨u, hu, hcu⟩ := exists_outer hC hCR h1 hb1 hc
  rw [Ex_eq_mis hC hCR h1 hb1 hu hcu, card_mis, ← hu]
  exact (mem_near.1 hcu).2

/-- The Voronoi cell of `c` is the subcube `c + 𝔽₂^{E_c}`: inside direction. -/
theorem near_of_mis_sub {x c : Fin n → ZMod 2} (hc : c ∈ C) (hsub : mis x c ⊆ Ex C c) :
    c ∈ near C x := by
  obtain ⟨u, hu, hcu⟩ := exists_outer hC hCR h1 hb1 hc
  rw [Ex_eq_mis hC hCR h1 hb1 hu hcu] at hsub
  -- `d(x, u) = d(u, c) - d(x, c)`
  have hxu : mis u x = mis u c \ mis x c := by
    ext k
    simp only [mem_mis, Finset.mem_sdiff]
    constructor
    · intro hk
      by_cases h1' : u k = c k
      · exfalso
        by_cases h2 : x k = c k
        · exact hk (h1'.trans h2.symm)
        · exact (mem_mis.1 (hsub (mem_mis.2 h2))) h1'
      · refine ⟨h1', fun h2 => ?_⟩
        rcases zmod2_cases (u k) with a | a <;> rcases zmod2_cases (c k) with b | b <;>
          rcases zmod2_cases (x k) with d | d <;> simp_all
    · rintro ⟨h1', h2⟩
      rw [not_not] at h2
      rw [h2]; exact h1'
  have hd : hammingDistVec u x + hammingDistVec x c = hammingDistVec u c := by
    rw [← card_mis, ← card_mis, ← card_mis, hxu, Finset.card_sdiff_of_subset hsub]
    have := Finset.card_le_card hsub
    omega
  have hlip := rho_le_rho_add hC x u
  have huc := (mem_near.1 hcu).2
  have hle : rho C x ≤ hammingDistVec x c := rho_le_dist hc
  exact mem_near.2 ⟨hc, by omega⟩

/-- The Voronoi cell of `c`: outside direction. -/
theorem mis_sub_of_near {x c : Fin n → ZMod 2} (hcx : c ∈ near C x) : mis x c ⊆ Ex C c := by
  obtain ⟨u, hu, hcu, hsub⟩ := walk_out hC hCR (fun y => c ∈ near C y ∧ mis x c ⊆ mis y c)
    (fun y h hy hh => by
      refine ⟨(near_up hC hh hy.1).1, fun k hk => ?_⟩
      have hyh := (near_up hC hh hy.1).2
      have hk' := hy.2 hk
      rw [mem_mis] at hk' ⊢
      have hkh : k ≠ h := fun e => hk' (e ▸ hyh)
      rw [flip_apply_ne _ (Ne.symm hkh)]; exact hk')
    x ⟨hcx, subset_refl _⟩
  rw [Ex_eq_mis hC hCR h1 hb1 hu hcu]; exact hsub

/-- Codewords that are neighbours share their exceptional set. -/
theorem Ex_neighbor {c : Fin n → ZMod 2} (hc : c ∈ C) {h : Fin n} (hh : h ∉ Ex C c) :
    Ex C (c + ind {h}) = Ex C c := by
  have hc' : c + ind {h} ∈ C := by rw [mem_Ex, not_not] at hh; exact hh
  by_contra hne
  have hsub : ¬ Ex C c ⊆ Ex C (c + ind {h}) := fun hs => hne (Finset.eq_of_subset_of_card_le hs
    (by rw [card_Ex hC hCR h1 hb1 hc, card_Ex hC hCR h1 hb1 hc']) ).symm
  obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hsub
  have hih : i ≠ h := fun e => hh (e ▸ hi)
  have hx : c + ind {i} ∉ C := mem_Ex.1 hi
  have hy : c + ind {h} + ind {i} ∈ C := by rw [mem_Ex, not_not] at hi'; exact hi'
  -- `c + e_i` has two nearest codewords at distance one
  have hd1 : hammingDistVec (c + ind {i}) c = 1 := by
    rw [dist_eq_weight, show c + ind {i} + c = (c + c) + ind {i} by abel, vec_add_self,
      zero_add, weight_ind_singleton]
  have hd2 : hammingDistVec (c + ind {i}) (c + ind {h} + ind {i}) = 1 := by
    rw [dist_eq_weight, show c + ind {i} + (c + ind {h} + ind {i}) =
      (c + c) + ind {h} + (ind {i} + ind {i}) by abel, vec_add_self, vec_add_self, zero_add,
      add_zero, weight_ind_singleton]
  have hr : rho C (c + ind {i}) = 1 := by
    have := rho_le_dist (C := C) (x := c + ind {i}) hc
    have h0 : rho C (c + ind {i}) ≠ 0 := fun e => hx ((rho_eq_zero_iff hC).1 e)
    omega
  have := near_eq_of_card_one hC (h1 _) (mem_near.2 ⟨hc, by rw [hd1, hr]⟩)
    (mem_near.2 ⟨hy, by rw [hd2, hr]⟩)
  have e : ind {h} + ind {i} = (0 : Fin n → ZMod 2) := by
    have h3 : c + ind {h} + ind {i} + c = c + c := by rw [← this]
    rw [vec_add_self, show c + ind {h} + ind {i} + c = (c + c) + (ind {h} + ind {i}) by abel,
      vec_add_self, zero_add] at h3
    exact h3
  have := congrFun e h
  simp [ind, Ne.symm hih] at this

/-- **Case `g_R = 1`, `b_{R-1} = 1`.**  The code is a coordinate subcube. -/
theorem subcube_of_one_one : IsSubcube C := by
  obtain ⟨c0, hc0⟩ := hC
  set E := Ex C c0
  -- translates of `c0` along `Eᶜ` stay in `C` with the same exceptional set
  have hT : ∀ T : Finset (Fin n), (∀ k ∈ T, k ∉ E) →
      c0 + ind T ∈ C ∧ Ex C (c0 + ind T) = E := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : (ind (∅ : Finset (Fin n)) : Fin n → ZMod 2) = 0 := by funext k; simp [ind]
      rw [this, add_zero]; exact ⟨hc0, rfl⟩
    | insert a T ha ih =>
      intro hTE
      obtain ⟨hm, hEx⟩ := ih fun k hk => hTE k (Finset.mem_insert_of_mem hk)
      have haE : a ∉ Ex C (c0 + ind T) := by rw [hEx]; exact hTE a (Finset.mem_insert_self a T)
      rw [ind_insert' ha, ← add_assoc]
      refine ⟨?_, ?_⟩
      · rw [mem_Ex, not_not] at haE; exact haE
      · rw [Ex_neighbor ⟨c0, hc0⟩ hCR h1 hb1 hm haE, hEx]
  refine ⟨E, c0, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · -- project `x` onto the translate class of `c0`
    set T := Finset.univ.filter fun k => k ∉ E ∧ x k ≠ c0 k
    obtain ⟨hcT, hExT⟩ := hT T (fun k hk => (Finset.mem_filter.1 hk).2.1)
    have hval : ∀ k, (c0 + ind T) k = if k ∈ T then c0 k + 1 else c0 k := by
      intro k; simp only [Pi.add_apply, ind]; split_ifs <;> simp
    have hsub : mis x (c0 + ind T) ⊆ Ex C (c0 + ind T) := by
      intro k hk
      rw [hExT]
      rw [mem_mis, hval] at hk
      by_contra hkE
      by_cases hxk : x k = c0 k
      · have : k ∉ T := by simp [T, hxk]
        rw [if_neg this] at hk; exact hk hxk
      · have : k ∈ T := by simp [T, hkE, hxk]
        rw [if_pos this] at hk
        exact hk ((zmod2_ne_iff _ _).1 (Ne.symm hxk))
    have hnear := near_of_mis_sub ⟨c0, hc0⟩ hCR h1 hb1 hcT hsub
    rw [near_of_mem ⟨c0, hc0⟩ hx, Finset.mem_singleton] at hnear
    intro i hi
    rw [← hnear, hval, if_neg]
    simp [T, hi]
  · set T := Finset.univ.filter fun k => x k ≠ c0 k
    obtain ⟨hcT, -⟩ := hT T (fun k hk hkE => (Finset.mem_filter.1 hk).2 (hx k hkE))
    have : c0 + ind T = x := by
      funext k
      simp only [Pi.add_apply, ind, T, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact ((zmod2_ne_iff _ _).1 (Ne.symm h)).symm
      · rw [not_not] at h; rw [h, add_zero]
    exact this ▸ hcT

end

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
