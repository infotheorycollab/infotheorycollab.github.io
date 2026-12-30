module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.OneError
public import Mathlib.Tactic.Ring

/-! Binary perfect-length obstruction via antipodal cube eigenfunctions. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {k l r : ℕ}
variable {F : V K k →ₗ[K] V K l}

theorem binary_values (hq : Fintype.card K = 2) (x : K) : x = 0 ∨ x = 1 := by
  have hu : ({0,1} : Finset K) = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simp [hq])
  simpa using (show x ∈ ({0,1} : Finset K) from hu.symm ▸ mem_univ x)

theorem binary_add (hq : Fintype.card K = 2) (x : K) : x + x = 0 := by
  rcases binary_values hq (x+x) with h|h
  · exact h
  rcases binary_values hq x with h'|h'
  · simp [h']
  rw [h'] at h
  simp at h

theorem cube_add (hq : Fintype.card K = 2) (x : V K k) : x + x = 0 :=
  funext fun i => binary_add hq (x i)

omit [DecidableEq K] [Fintype K] in
theorem sum_axes (K : Type) [Field K] (k : ℕ) :
    ∑ i, (axis i : V K k) = 1 := by
  funext j
  simp [axis]

/-- The degree of a nonzero eigenfunction has the same parity as its
antipodal sign. Eliminate coordinates by taking a difference unless the
function is already constant along that coordinate. -/
theorem cube_eigen (hq : Fintype.card K = 2) (S : Finset (Fin k))
    (f : V K k → ℤ) (a b : ℤ) (hb : b = 1 ∨ b = -1)
    (hn : ∃ x, f x ≠ 0)
    (he : ∀ x, ∑ i ∈ S, f (x + axis i) = a * f x)
    (hs : ∀ x, f (x + ∑ i ∈ S, axis i) = b * f x) :
    ((S.card : ℤ) - a - (1-b)) % 4 = 0 := by
  induction S using Finset.induction_on generalizing f a b with
  | empty =>
    obtain ⟨x,hx⟩ := hn
    have he' := he x
    have hs' := hs x
    simp only [sum_empty,add_zero] at he' hs'
    have ha := (mul_eq_zero.mp he'.symm).resolve_right hx
    have hb' := mul_right_cancel₀ hx (show b * f x = 1 * f x by rw [one_mul,hs'.symm])
    simp [ha,hb']
  | @insert i S hi ih =>
    simp only [sum_insert hi] at he hs
    rw [card_insert_of_notMem hi]
    by_cases h : ∀ x, f (x + axis i) = f x
    · have he' (x) : ∑ j ∈ S, f (x + axis j) = (a-1)*f x := by
        have he' := he x
        rw [h] at he'
        rw [sub_mul,one_mul]
        omega
      have hs' (x) : f (x + ∑ j ∈ S, axis j) = b*f x := by
        have h' := hs x
        rw [add_comm (axis i),←add_assoc,h] at h'
        exact h'
      have := ih f (a-1) b hb hn he' hs'
      omega
    push Not at h
    obtain ⟨x,hx⟩ := h
    let g (x : V K k) := f (x + axis i) - f x
    have inv (x) : x + (axis i : V K k) + axis i = x := by rw [add_assoc,cube_add hq,add_zero]
    have he' (y) : ∑ j ∈ S, g (y + axis j) = (a+1)*g y := by
      have h₁ := he (y + axis i)
      have h₂ := he y
      rw [inv] at h₁
      unfold g
      rw [sum_sub_distrib,add_mul,one_mul,mul_sub]
      simp_rw [add_right_comm y _ (axis i)]
      omega
    have hs' (y) : g (y + ∑ j ∈ S, axis j) = (-b)*g y := by
      have h₁ := hs (y + axis i)
      have h₂ := hs y
      rw [←add_assoc,inv] at h₁
      rw [add_comm (axis i),←add_assoc] at h₂
      unfold g
      rw [h₂,h₁,neg_mul,mul_sub]
      omega
    have := ih g (a+1) (-b) (by omega) ⟨x,sub_ne_zero.mpr hx⟩ he' hs'
    omega

def spin (j : Fin r) (x : V K r) : ℤ := if x j = 0 then 1 else -1

theorem spin_flip (hq : Fintype.card K = 2) (j : Fin r) (x : V K r) :
    spin j (x + axis j) = - spin j x := by
  rcases binary_values hq (x j) with h|h <;> simp [spin,axis,h,binary_add hq]

theorem spin_sum (hq : Fintype.card K = 2) (j : Fin r) :
    ∑ x : V K r, spin j x = 0 := by
  have he := Fintype.sum_equiv (Equiv.addRight (axis j : V K r)) (fun x => -spin j x)
    (spin j) (fun x => (spin_flip hq j x).symm)
  rw [sum_neg_distrib] at he
  omega

omit [Fintype K] in
theorem neighbor_dist (x : V K k) (i : Fin k) :
    hammingDist (x + axis i) x = 1 := by
  rw [←wt_sub,add_sub_cancel_left]
  simpa using axis_weight i (1:K) one_ne_zero

omit [DecidableEq K] [Fintype K] in
theorem neighbor_inj (x : V K k) : Function.Injective (fun i => x + axis i) := by
  intro i j h
  have he := congrFun (add_left_cancel h) i
  by_contra hne
  simp [axis,Ne.symm hne] at he

theorem spin_ball (hq : Fintype.card K = 2) (j : Fin r) (x : V K r) :
    ∑ y ∈ ball x 1, spin j y = (r-1 : ℤ) * spin j x := by
  let u (i : Fin r) := x + axis i
  have hnot : x ∉ univ.image u := by
    rintro hx
    obtain ⟨i,_,h⟩ := mem_image.mp hx
    have hh := neighbor_dist x i
    rw [show x + axis i = x from h,hammingDist_self] at hh
    contradiction
  have he : ball x 1 = insert x (univ.image u) := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy
      apply ball_iff.mpr
      rcases mem_insert.mp hy with rfl|h
      · simp
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [hammingDist_comm]
      exact (neighbor_dist x i).le
    rw [card_ball,card_insert_of_notMem hnot,card_image_of_injective _ (neighbor_inj x)]
    simp [hq,sum_range_succ,add_comm]
  have hspin (i) : spin j (u i) = spin j x - (if i=j then 2 * spin j x else 0) := by
    by_cases h : i = j
    · subst i
      rw [show u j = x + axis j from rfl,spin_flip hq]; simp; omega
    simp [u,spin,axis,h]
  rw [he,sum_insert hnot,sum_image (neighbor_inj x).injOn]
  rw [sum_congr rfl (fun i _ => hspin i)]
  rw [sum_sub_distrib]
  simp
  ring

omit [Fintype K] in
theorem distinct_count (h0 : ∀ i, F (axis i) ≠ 0)
    (hi : Function.Injective (fun i => K ∙ F (axis i))) :
    (points F).card = k := by
  classical
  unfold points
  rw [card_image_of_injective _ hi,filter_true_of_mem (fun i _ => h0 i)]
  simp

theorem binary_length (hr : 3 ≤ r) :
    4 ≤ 2^r - 1 - r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem binary_perfect_obstruction (hq : Fintype.card K = 2) (hr : 3 ≤ r)
    (hk : k = 2^r - 1 - r) (h0 : ∀ i, F (axis i) ≠ 0)
    (hi : Function.Injective (fun i => F (axis i)))
    {p : V K k → V K r} (hp : Valid F 1 p) (hper : ∀ x, p (x+1) = p x) : False := by
  let j : Fin r := ⟨0,by omega⟩
  let f (x : V K k) := spin j (p x)
  have he (x : V K k) : ∑ i, f (x + axis i) = (1-(r : ℤ))*f x := by
    let u (i : Fin k) := p (x + axis i)
    have hu : Function.Injective u := by
      intro i s h
      by_contra hn
      have hd := hp (x + axis i) (x + axis s) (by
        rw [map_add,map_add]
        exact fun e => hn (hi (add_left_cancel e)))
      have hh := hammingDist_triangle (x + axis i) x (x + axis s)
      rw [hammingDist_comm x,neighbor_dist,neighbor_dist] at hh
      rw [show p (x+axis i) = p (x+axis s) from h,hammingDist_self] at hd
      omega
    have him : univ.image u = (ball (p x) 1)ᶜ := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        have hd := hp (x + axis i) x (by simpa using h0 i)
        rw [neighbor_dist,hammingDist_comm (p _)] at hd
        rw [mem_compl,ball_iff]
        unfold u
        omega
      rw [card_image_of_injective _ hu,card_compl,card_ball]
      simp [hq,hk,sum_range_succ]
      omega
    have hh := sum_add_sum_compl (ball (p x) 1) (spin j)
    rw [spin_ball hq,←him,sum_image hu.injOn,spin_sum hq] at hh
    change ∑ i, spin j (u i) = (1-(r : ℤ))*spin j (p x)
    rw [show 1-(r : ℤ) = -((r:ℤ)-1) by ring,neg_mul]
    omega
  have hn : ∃ x, f x ≠ 0 := ⟨0, by simp [f,spin]; split <;> decide⟩
  have hs (x : V K k) : f (x + ∑ i, axis i) = 1*f x := by simp [sum_axes,f,hper]
  have h := cube_eigen hq univ f _ 1 (.inl rfl) hn he hs
  rw [card_univ,Fintype.card_fin] at h
  have hv := binary_length hr
  have hd : 4 ∣ 2^r := pow_dvd_pow 2 (show 2 ≤ r by omega)
  omega


theorem binary_lines (hq : Fintype.card K = 2) {z : Fin k → V K r}
    (h0 : ∀ i, z i ≠ 0) (hi : Function.Injective z) :
    Function.Injective (fun i => K ∙ z i) := by
  intro i j h
  change K ∙ z i = K ∙ z j at h
  have hm : z i ∈ K ∙ z j := h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  rcases binary_values hq c with rfl|rfl
  · rw [zero_smul] at hc; exact (h0 i hc.symm).elim
  rw [one_smul] at hc
  exact hi hc.symm

theorem binary_perfect_gap (hq : Fintype.card K = 2) (hr : 3 ≤ r)
    (hk : k = 2^r - 1 - r) (hl : 0 < l) (hf : Function.Surjective F)
    (h0 : ∀ i, F (axis i) ≠ 0) (hi : Function.Injective (fun i => F (axis i)))
    (hones : F 1 = 0) :
    red F 1 .unrestricted = r ∧ r+1 ≤ red F 1 .coset ∧ 1 ≤ (gaps F 1).1 := by
  have hcount := distinct_count h0 (binary_lines hq h0 hi)
  have hk' := binary_length hr
  have hle : red F 1 .unrestricted ≤ r := by
    rw [threshold_iff hl hf,hcount,hq]; simp [hk]
  have hgt : ¬red F 1 .unrestricted ≤ r-1 := by
    rw [threshold_iff hl hf,hcount,hq]
    have hpow : 2^r = 2^(r-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    simp
    omega
  have hlo : r+1 ≤ red F 1 .coset := by
    by_contra! h
    have he : red F 1 .coset = r := by
      have := (le_min_iff.mp (basic_order F 1).1).2
      omega
    have hv := attained F 1 .coset
    rw [he] at hv
    obtain ⟨p,hp⟩ := hv
    exact binary_perfect_obstruction hq hr hk h0 hi hp (by simp [hones])
  simp only [gaps]
  omega

/-- Correct the column sum by changing one prefix and tagging that column
and one other. A choice among four distinct prefixes avoids all collisions. -/
theorem tag_columns (hq : Fintype.card K = 2) (hk : 4 ≤ k)
    {z : Fin k → V K r} (hz : ∀ i, 2 ≤ hammingNorm (z i))
    (hi : Function.Injective z) :
    ∃ w : Fin k → V K (r+1), (∀ i, 2 ≤ hammingNorm (w i)) ∧
      Function.Injective w ∧ ∑ i, w i = 0 := by
  let S := ∑ i, z i
  obtain ⟨i,hiS⟩ : ∃ i, z i ≠ S := by
    by_contra! h
    let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,by omega⟩
    have hab := congrArg Fin.val (hi ((h a).trans (h b).symm))
    exact Nat.zero_ne_one hab
  have hne : z i + S ≠ 0 := by
    intro h
    have he := cube_add hq S
    exact hiS (add_right_cancel (h.trans he.symm))
  obtain ⟨j,hji,hj⟩ : ∃ j, j ≠ i ∧ z j ≠ z i + S := by
    by_contra! h
    have hs : (univ.image z) ⊆ {z i,z i + S} := by
      intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      by_cases ha : a = i
      · simp [ha]
      simp [h a ha]
    have hle := card_le_card hs
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hle
    have := card_insert_le (z i) ({z i + S} : Finset (V K r))
    rw [card_singleton] at this
    omega
  let y (a) := z a + if a = i then S else 0
  let b (a : Fin k) : K := (if a = i then 1 else 0) + (if a = j then 1 else 0)
  let w (a) : V K (r+1) := Fin.addCases (motive := fun _ => K) (y a) (fun _ => b a)
  have hy (a) : y a ≠ 0 := by
    by_cases h : a = i
    · simpa [y,h] using hne
    simp [y,h]
    exact hammingNorm_pos_iff.mp (lt_of_lt_of_le (by decide) (hz a))
  have hb (a) : b a = 1 ↔ a = i ∨ a = j := by
    by_cases h : a = i
    · simp [h,b,hji.symm]
    by_cases h' : a = j <;> simp [h,h',b,hji]
  have hw (a) : hammingNorm (w a) = hammingNorm (y a) + (if b a = 0 then 0 else 1) := by
    rw [←hammingDist_zero_right,dist_sum,Fin.sum_univ_add,←hammingDist_zero_right,dist_sum]
    simp [w]
  have unique (a) (h : w i = w a) : a = i := by
    have he : b i = b a := by simpa [w] using congrFun h (Fin.natAdd r (0:Fin 1))
    have hb' := (hb a).mp (he.symm.trans ((hb i).mpr (.inl rfl)))
    rcases hb' with ha|rfl
    · exact ha
    apply False.elim
    apply hj
    funext t
    simpa [w,y,hji] using congrFun h.symm (Fin.castAdd 1 t)
  refine ⟨w,?_,?_,?_⟩
  · intro a
    rw [hw]
    by_cases ha : a = i
    · rw [(hb a).mpr (.inl ha)]
      have hpos := hammingNorm_pos_iff.mpr (hy a)
      simpa using (Nat.add_le_add_right hpos 1)
    have hle := hz a
    simp only [y,ha,ite_false,add_zero]
    omega
  · intro a c he
    by_cases ha : a = i
    · subst a; exact (unique c he).symm
    by_cases hc : c = i
    · subst c; exact unique a he.symm
    apply hi
    funext t
    simpa [w,y,ha,hc] using congrFun he (Fin.castAdd 1 t)
  funext t
  cases t using Fin.addCases with
  | left t =>
    have he : ∑ a, y a = 0 := by
      unfold y
      rw [sum_add_distrib]
      simpa [S] using cube_add hq S
    simpa [Finset.sum_apply,w] using congrFun he t
  | right t =>
    simp [Finset.sum_apply,w,b,sum_add_distrib,binary_add hq]

theorem binary_perfect_exact (hq : Fintype.card K = 2) (hr : 3 ≤ r)
    (hk : k = 2^r - 1 - r) (hl : 0 < l) (hf : Function.Surjective F)
    (h0 : ∀ i, F (axis i) ≠ 0) (hi : Function.Injective (fun i => F (axis i)))
    (hker : ∀ x, F x = 0 ↔ x = 0 ∨ x = 1) :
    red F 1 .cosetLinear = r+1 ∧ red F 1 .coset = r+1 ∧ (gaps F 1).1 = 1 := by
  have hg := binary_perfect_gap hq hr hk hl hf h0 hi ((hker _).mpr (.inr rfl))
  have hc : (Fintype.card K - 1)*k ≤ (heavy K r).card := by
    rw [heavy_card,hq,hk]
    simp
    omega
  obtain ⟨z,hz,hzi⟩ := heavy_columns k hc
  have hz' : Function.Injective z := fun i j h => hzi (congrArg (fun x => K ∙ x) h)
  obtain ⟨w,hw,hwi,hw0⟩ := tag_columns hq (hk.symm ▸ binary_length hr) hz hz'
  have hle : LinearMap.ker F ≤ LinearMap.ker (fromCols w) := by
    intro x hx
    rw [LinearMap.mem_ker]
    rcases (hker x).mp hx with rfl|rfl
    · exact map_zero _
    simp [fromCols,hw0]
  obtain ⟨p,hp⟩ := factor_kernel hf hle
  have hw' := binary_lines hq (fun i => hammingNorm_pos_iff.mp
    (lt_of_lt_of_le (by decide) (hw i))) hwi
  have hu : red F 1 .cosetLinear ≤ r+1 := red_le ⟨p, by rw [hp]; exact valid_columns hw hw'⟩
  have hle' := (max_le_iff.mp (basic_order F 1).2.2).2
  simp only [gaps]
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
