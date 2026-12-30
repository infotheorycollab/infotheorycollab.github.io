module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset

/-! Leader shells and the packing bounds. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset

variable {K : Type} [Field K] [DecidableEq K] {k n l r t : ℕ}
variable {F : V K k →ₗ[K] V K l} {p : V K k → V K r}

theorem wt_triangle (x y : V K k) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have h := hammingDist_triangle (0 : V K k) x (x+y)
  rw [hammingDist_zero_left, hammingDist_eq_hammingNorm x,
    neg_add_cancel_left] at h
  exact h

theorem wt_sub (x y : V K k) :
    hammingNorm (x - y) = hammingDist x y := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_add_neg, add_comm]

theorem wt_of_sub (x y : V K k) :
    hammingNorm (x - y) ≤ hammingNorm x + hammingNorm y := by
  rw [wt_sub]
  simpa using hammingDist_triangle x 0 y

theorem axis_weight (i : Fin k) (c : K) (hc : c ≠ 0) :
    hammingNorm (c • (axis i : V K k)) = 1 := by
  have he : univ.filter (fun j => (c • (axis i : V K k)) j ≠ 0) = {i} := by
    ext j
    by_cases h : i = j <;> simp [axis, h, hc, eq_comm]
  unfold hammingNorm
  rw [he, card_singleton]

theorem one_axis {x : V K k} (hx : hammingNorm x = 1) :
    ∃ i : Fin k, ∃ c : K, c ≠ 0 ∧ x = c • axis i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hx
  have hj (j) : x j ≠ 0 ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun a => x a ≠ 0) ↔ j ∈ ({i} : Finset (Fin k))
      from by rw [hi])
  refine ⟨i,x i,(hj i).mpr rfl,?_⟩
  funext j
  by_cases h : i = j
  · subst j; simp [axis]
  have hz : x j = 0 := not_not.mp (mt (hj j).mp (Ne.symm h))
  simp [axis,h,hz]

variable [Fintype K]

def shell (F : V K k →ₗ[K] V K l) (j : ℕ) : Finset (V K l) := by
  classical
  exact univ.filter fun y => y ∈ syndromeBall F j ∧ ∀ i < j, y ∉ syndromeBall F i

theorem mem_shell {j : ℕ} {y : V K l} :
    y ∈ shell F j ↔ y ∈ syndromeBall F j ∧ ∀ i < j, y ∉ syndromeBall F i := by
  classical
  simp [shell]

theorem shell_zero (F : V K k →ₗ[K] V K l) : shell F 0 = {0} := by
  ext y
  simp [mem_shell, syndromeBall]

theorem shell_succ (F : V K k →ₗ[K] V K l) (j : ℕ) :
    ↑(shell F (j+1)) = syndromeBall F (j+1) \ syndromeBall F j := by
  ext y
  rw [mem_coe, mem_shell, Set.mem_sdiff]
  exact and_congr_right fun _ => ⟨fun h => h j (by omega), fun h i hi ⟨x,hx,hw⟩ =>
    h ⟨x,hx,by omega⟩⟩

theorem shell_one {y : V K l} :
    y ∈ shell F 1 ↔ y ≠ 0 ∧ ∃ x, F x = y ∧ hammingNorm x = 1 := by
  rw [← mem_coe, shell_succ, Set.mem_sdiff]
  have h0 : syndromeBall F 0 = {0} := by ext; simp [syndromeBall]
  rw [h0, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x,hx,hw⟩,h⟩
    have hx0 : x ≠ 0 := fun he => h (hx.symm.trans (by rw [he,map_zero]))
    have := hammingNorm_pos_iff.mpr hx0
    exact ⟨h,x,hx,by omega⟩
  rintro ⟨h,x,hx,hw⟩
  exact ⟨⟨x,hx,hw.le⟩,h⟩

theorem shell_one_card (F : V K k →ₗ[K] V K l) :
    (shell F 1).card = (Fintype.card K - 1) * (points F).card := by
  classical
  choose a ha he using fun z : ↥(points F) => mem_points.mp z.property
  let I := ((univ : Finset K).erase 0) ×ˢ (points F).attach
  let v (x : K × ↥(points F)) := x.1 • F (axis (a x.2))
  have hs : shell F 1 = I.image v := by
    ext y
    rw [shell_one, mem_image]
    constructor
    · rintro ⟨hy, x, hx, hw⟩
      obtain ⟨i, c, hc, rfl⟩ := one_axis hw
      rw [map_smul] at hx
      have hi : F (axis i) ≠ 0 := by
        intro h; rw [h, smul_zero] at hx; exact hy hx.symm
      let z : ↥(points F) := ⟨K ∙ F (axis i), mem_points.mpr ⟨i,hi,rfl⟩⟩
      have hm : y ∈ K ∙ F (axis (a z)) := by
        rw [he]
        exact Submodule.mem_span_singleton.mpr ⟨c,hx⟩
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hm
      have hb' : b ≠ 0 := by
        intro h; rw [h, zero_smul] at hb; exact hy hb.symm
      exact ⟨(b,z), by simp [I,hb'],hb⟩
    rintro ⟨⟨c,z⟩,h,rfl⟩
    have hc : c ≠ 0 := (mem_erase.mp (mem_product.mp h).1).1
    exact ⟨smul_ne_zero hc (ha z), c • axis (a z), map_smul _ _ _, axis_weight _ _ hc⟩
  have inj : Set.InjOn v I := by
    rintro ⟨c,z⟩ hz ⟨d,w⟩ hw h
    have hc : c ≠ 0 := (mem_erase.mp (mem_product.mp hz).1).1
    have hd : d ≠ 0 := (mem_erase.mp (mem_product.mp hw).1).1
    change c • F (axis (a z)) = d • F (axis (a w)) at h
    have heq : z = w := by
      apply Subtype.ext
      rw [← he z, ← he w, ← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc),
        h, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hd)]
    subst w
    exact Prod.ext (smul_left_injective K (ha z) h) rfl
  rw [hs, card_image_of_injOn inj]
  simp [I]

def Packing (t : ℕ) (P : Finset (V K r)) : Prop :=
  (∀ x ∈ P, 2*t ≤ hammingNorm x) ∧
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2*t-1 ≤ hammingDist x y

def packingNumber (K : Type) [Field K] [DecidableEq K] [Fintype K] (r t : ℕ) : ℕ := by
  classical
  exact (univ.filter fun P : Finset (V K r) => Packing t P).sup card

theorem packing_le {P : Finset (V K r)} (h : Packing t P) :
    P.card ≤ packingNumber K r t := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem packing_bound (ht : 1 ≤ t) (hp : Valid F t p) :
    (Fintype.card K - 1) * (points F).card ≤ packingNumber K r t := by
  classical
  choose a ha hw using fun y : ↥(shell F 1) => (shell_one.mp y.property).2
  let u (y : ↥(shell F 1)) := p (a y) - p 0
  have wh (y : ↥(shell F 1)) : 2*t ≤ hammingNorm (u y) := by
    have h := hp (a y) 0 (by rw [ha,map_zero]; exact (shell_one.mp y.property).1)
    rw [hammingDist_zero_right,hw] at h
    unfold u
    rw [wt_sub]
    omega
  have sep (y z : ↥(shell F 1)) (h : y ≠ z) : 2*t-1 ≤ hammingDist (u y) (u z) := by
    have hh := hp (a y) (a z) (by rw [ha,ha]; exact fun e => h (Subtype.ext e))
    have h' := wt_of_sub (a y) (a z)
    rw [wt_sub, hw, hw] at h'
    unfold u
    rw [← wt_sub, sub_sub_sub_cancel_right, wt_sub]
    omega
  have hinj : Function.Injective u := by
    intro y z e
    by_contra h
    have hh := sep y z h
    rw [e,hammingDist_self] at hh
    omega
  rw [← shell_one_card, ← card_attach, ← card_image_of_injective _ hinj]
  apply packing_le
  constructor
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact wh y
  intro x hx y hy hne
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  exact sep _ _ (fun e => hne (congrArg u e))

theorem nu_Mqrt (F : V K k →ₗ[K] V K l) (ht : 1 ≤ t) :
    (Fintype.card K - 1) * (points F).card ≤ packingNumber K (red F t .unrestricted) t := by
  obtain ⟨p,hp⟩ := attained F t .unrestricted
  exact packing_bound ht hp

def volume (q r t : ℕ) := ∑ i ∈ range (t+1), r.choose i * (q - 1)^i

def ball (v : V K r) (d : ℕ) := univ.filter fun w => hammingDist v w ≤ d

omit [Field K] in
theorem ball_iff {v w : V K r} {d : ℕ} :
    w ∈ ball v d ↔ hammingDist v w ≤ d := by simp [ball]

-- Generalize the support count in Known.Coding from Fin q to any alphabet.
def sphere (v : V K r) (d : ℕ) := univ.filter fun w => hammingDist v w = d

omit [Field K] in
theorem card_sphere {n : ℕ} (x : Fin n → K) (i : ℕ) :
    (sphere x i).card = n.choose i * (Fintype.card K - 1) ^ i := by
  classical
  let D : (Fin n → K) → Finset (Fin n) := fun y => Finset.univ.filter (fun j => x j ≠ y j)
  have hmaps : ((sphere x i : Finset (Fin n → K)) : Set (Fin n → K)).MapsTo D
      (Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    intro y hy
    simp only [sphere, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hy⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
      ((sphere x i).filter (fun y => D y = S)).card = (Fintype.card K - 1) ^ i := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have heq : (sphere x i).filter (fun y => D y = S) =
        Fintype.piFinset (fun j => if j ∈ S then Finset.univ.erase (x j) else {x j}) := by
      ext y
      simp only [sphere, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, hD⟩ j
        have hj : j ∈ S ↔ x j ≠ y j := by rw [← hD]; simp [D]
        split_ifs with h
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact fun e => (hj.mp h) e.symm
        · simp only [Finset.mem_singleton]
          by_contra e
          exact h (hj.mpr (Ne.symm e))
      · intro hy
        have hD : D y = S := by
          ext j
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hy j
          split_ifs at this with h
          · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at this
            exact ⟨fun _ => h, fun _ e => this e.symm⟩
          · simp only [Finset.mem_singleton] at this
            exact ⟨fun e => absurd this.symm e, fun e => absurd e h⟩
        refine ⟨?_, hD⟩
        show (D y).card = i
        rw [hD, hS.2]
    rw [heq, Fintype.card_piFinset]
    have hc : ∀ j, (if j ∈ S then Finset.univ.erase (x j) else ({x j} : Finset (K))).card =
        if j ∈ S then Fintype.card K - 1 else 1 := by
      intro j
      split_ifs
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      · rfl
    simp_rw [hc]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS.2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

omit [Field K] in
theorem card_ball {n : ℕ} (x : Fin n → K) (r : ℕ) :
    (ball x r).card = ∑ i ∈ Finset.range (r + 1), n.choose i * (Fintype.card K - 1) ^ i := by
  classical
  have hmaps : ((ball x r : Finset (Fin n → K)) : Set (Fin n → K)).MapsTo
      (hammingDist x) (Finset.range (r + 1)) := by
    intro y hy
    simp only [ball, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    rw [Finset.mem_coe, Finset.mem_range]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← card_sphere x i]
  congr 1
  ext y
  simp only [ball, sphere, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range] at hi ⊢
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

theorem shell_bound (hp : Valid F t p)
    (hvol : ∀ (v : V K r) d, (ball v d).card = volume (Fintype.card K) r d) :
    ∑ j ∈ range (t+1), (shell F j).card * volume (Fintype.card K) r (t-j)
      ≤ (Fintype.card K)^r := by
  classical
  have hrep (j : ℕ) (y : V K l) : ∃ x, y ∈ shell F j → F x = y ∧ hammingNorm x ≤ j := by
    by_cases h : y ∈ shell F j
    · obtain ⟨x,hx,hw⟩ := (mem_shell.mp h).1
      exact ⟨x,fun _ => ⟨hx,hw⟩⟩
    exact ⟨0,fun hy => (h hy).elim⟩
  choose a ha using hrep
  let B (j : ℕ) (y : V K l) := ball (p (a j y)) (t-j)
  have key {i j : ℕ} {y z : V K l} {u : V K r}
      (hi : i ≤ t) (hj : j ≤ t) (hy : y ∈ shell F i) (hz : z ∈ shell F j)
      (hu : u ∈ B i y) (hv : u ∈ B j z) : y = z := by
    by_contra hne
    obtain ⟨h1,h2⟩ := ha i y hy
    obtain ⟨h3,h4⟩ := ha j z hz
    have h := hp (a i y) (a j z) (by rwa [h1,h3])
    have h' := hammingDist_triangle (a i y) 0 (a j z)
    rw [hammingDist_zero_right, hammingDist_zero_left] at h'
    have h'' := hammingDist_triangle (p (a i y)) u (p (a j z))
    rw [hammingDist_comm u] at h''
    have h₅ := ball_iff.mp hu
    have h₆ := ball_iff.mp hv
    omega
  let C (j : ℕ) := (shell F j).biUnion (B j)
  have inner (j) (hj : j ∈ range (t+1)) :
      (C j).card = (shell F j).card * volume (Fintype.card K) r (t-j) := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hj)
    have hdisj : (shell F j : Set (V K l)).PairwiseDisjoint (B j) := by
      intro y hy z hz hne
      exact disjoint_left.mpr fun _ hu hv => hne (key hle hle hy hz hu hv)
    unfold C
    rw [card_biUnion hdisj]
    simp [B,hvol]
  have outer : (range (t+1) : Set ℕ).PairwiseDisjoint C := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨y,hy,hu⟩ := mem_biUnion.mp hu
    obtain ⟨z,hz,hv⟩ := mem_biUnion.mp hv
    have he := key (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj)) hy hz hu hv
    subst z
    obtain ⟨hi₁,hi₂⟩ := mem_shell.mp hy
    obtain ⟨hj₁,hj₂⟩ := mem_shell.mp hz
    rcases lt_or_gt_of_ne hne with h|h
    · exact hj₂ i h hi₁
    exact hi₂ j h hj₁
  have hcard := card_le_univ ((range (t+1)).biUnion C)
  rw [card_biUnion outer, sum_congr rfl inner] at hcard
  simpa [V, Fintype.card_fun] using hcard

theorem multi_shell_bound (hp : Valid F t p) :
    ∑ j ∈ range (t+1), (shell F j).card * volume (Fintype.card K) r (t-j)
      ≤ (Fintype.card K)^r := shell_bound hp card_ball

theorem multi_shell (F : V K k →ₗ[K] V K l) (t : ℕ) :
    let r := red F t .unrestricted
    ∑ j ∈ range (t+1), (shell F j).card * volume (Fintype.card K) r (t-j)
      ≤ (Fintype.card K)^r := by
  obtain ⟨p,hp⟩ := attained F t .unrestricted
  exact multi_shell_bound hp

/-- Classical minimum length. Distinct input labels index all q^l codewords. -/
def classicalLength (K : Type) [Field K] [DecidableEq K] (l d : ℕ) :=
  sInf {r : ℕ | ∃ f : V K l → V K r, ∀ x y, x ≠ y → d ≤ hammingDist (f x) (f y)}

omit [Fintype K] in
theorem classical_upper (F : V K k →ₗ[K] V K l) (t : ℕ) :
    red F t .coset ≤ classicalLength K l (2*t) := by
  have h : {r : ℕ | ∃ f : V K l → V K r, ∀ x y, x ≠ y → 2*t ≤ hammingDist (f x) (f y)}.Nonempty :=
    ⟨_, copies K l (2*t), fun _ _ hxy => copies_dist hxy _⟩
  unfold classicalLength
  obtain ⟨f,hf⟩ := Nat.sInf_mem h
  apply red_le
  refine ⟨f,fun x y hxy => ?_⟩
  have := hammingDist_pos.mpr (fun e => hxy (congrArg F e) : x ≠ y)
  have := hf _ _ hxy
  simp only [Function.comp_apply]
  omega

omit [Fintype K] in
theorem pad {s : ℕ} (h : r ≤ s) (hp : Valid F t p) : Feasible F t s .unrestricted := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨fun x => Fin.addCases (motive := fun _ => K) (p x) (fun _ : Fin d => 0), ?_⟩
  intro x y hxy
  apply (hp x y hxy).trans
  refine Nat.add_le_add_left ?_ _
  rw [dist_sum, dist_sum, Fin.sum_univ_add]
  simp

theorem packing_exact (F : V K k →ₗ[K] V K l) (ht : 1 ≤ t)
    (h : let r := classicalLength K l (2*t) - 1
         (Fintype.card K)^r < ∑ j ∈ range (t+1),
           (shell F j).card * volume (Fintype.card K) r (t-j) ∨
         packingNumber K r t < (Fintype.card K - 1) * (points F).card) :
    red F t .unrestricted = classicalLength K l (2*t) ∧
      red F t .coset = classicalLength K l (2*t) ∧ (gaps F t).1 = 0 := by
  have hle := (le_min_iff.mp (basic_order F t).1).2
  have hu := classical_upper F t
  have hl : classicalLength K l (2*t) ≤ red F t .unrestricted := by
    by_contra! hl
    obtain ⟨p,hp⟩ := attained F t .unrestricted
    obtain ⟨p',hp'⟩ := pad (s := classicalLength K l (2*t) - 1) (by omega) hp
    exact h.elim (not_lt_of_ge (multi_shell_bound hp')) (not_lt_of_ge (packing_bound ht hp'))
  simp only [gaps]
  omega

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
