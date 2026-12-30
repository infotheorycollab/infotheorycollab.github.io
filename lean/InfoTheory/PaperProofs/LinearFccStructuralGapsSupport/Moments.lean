module

public import InfoTheory.PaperProofs.LinearFccStructuralGapsSupport.NormCodes
public import Mathlib.Tactic.LinearCombination

/-! Weighted moments and the dimension obstruction for projected norms. -/
@[expose] public section
noncomputable section

namespace InfoTheory.PaperProofs.LinearFccStructuralGaps
open Finset Module LinearMap.BilinForm

variable {K L Q : Type} [Field K] [Field L] [Field Q] {w m : ℕ}

def avg (c : V L w) : V L w →ₗ[L] L := weighted c 1

theorem avg_apply (c x : V L w) : avg c x = ∑ i, c i * x i := by
  simp [avg,weighted_apply]

theorem avg_pair (c x y : V L w) : avg c (x*y) = weighted c x y := by
  simp [avg_apply,weighted_apply,mul_assoc]

theorem support_index [DecidableEq K] [Fintype L] [Algebra K L] (v : L → K)
    (hw : hammingNorm v = w) :
    ∃ x : V L w, Function.Injective x ∧ (∀ i, v (x i) ≠ 0) ∧
      ∀ g : L → L, vanishes v g → avg (fun i => algebraMap K L (v (x i))) (g ∘ x) = 0 := by
  classical
  let T := univ.filter fun i => v i ≠ 0
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥T = w by rw [Fintype.card_coe];exact hw)).symm
  refine ⟨fun i => e i,Subtype.val_injective.comp e.injective,
    fun i => (mem_filter.mp (e i).property).2,?_⟩
  intro g hg
  rw [avg_apply]
  calc
    _ = ∑ i : ↥T, algebraMap K L (v i) * g i := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ i ∈ T, algebraMap K L (v i) * g i := by simpa using sum_attach T (fun i => algebraMap K L (v i) * g i)
    _ = ∑ i, algebraMap K L (v i) * g i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hz : v i = 0 := by simpa [T] using hi
      simp [hz]
    _ = 0 := hg

def affineV (a b : L) (x : V L w) := a • x + b • (1 : V L w)

theorem affine_mul (a b : L) (x y : V L w) :
    affineV a b x * y = a • (x*y) + b • y := by
  funext i; simp [affineV,add_mul,mul_assoc]

theorem affine_pair {c x y : V L w} (a b d e : L) (h0 : avg c 1 = 0)
    (hx : avg c x = 0) (hy : avg c y = 0) (h : avg c (x*y) = 0) :
    avg c (affineV a b x * affineV d e y) = 0 := by
  rw [affine_mul,mul_comm x,affine_mul,mul_comm y]
  simp only [affineV,map_add,map_smul,h,h0,hx,hy,smul_zero,add_zero]

theorem affine_triple {c x y z : V L w} (a b d e f g : L)
    (h0 : avg c 1 = 0) (hx : avg c x = 0) (hy : avg c y = 0) (hz : avg c z = 0)
    (hxy : avg c (x*y) = 0) (hxz : avg c (x*z) = 0) (hyz : avg c (y*z) = 0)
    (h : avg c (x*y*z) = 0) :
    avg c (affineV a b x * affineV d e y * affineV f g z) = 0 := by
  rw [mul_comm _ (affineV f g z),affine_mul,map_add,map_smul,map_smul,
    affine_pair a b d e h0 hx hy hxy,smul_zero,add_zero]
  rw [mul_comm z,mul_assoc,affine_mul,affine_mul,mul_add,mul_smul_comm,mul_smul_comm]
  simp only [map_add,map_smul,hyz,hxz,hz,← mul_assoc,h,smul_zero,add_zero]

variable [Fintype Q] [Fintype L] [Algebra Q L]

def orb (Q : Type) [Field Q] [Fintype Q] [Algebra Q L] (x : V L w) (i : Fin 5) : V L w :=
  fun j => conjugate Q L i.val (x j)

structure LowMoments (Q : Type) [Field Q] [Fintype Q] [Algebra Q L] (c x : V L w) : Prop where
  zero : avg c 1 = 0
  one : ∀ i, avg c (orb Q x i) = 0
  two : ∀ i j, i ≠ j → avg c (orb Q x i * orb Q x j) = 0
  three : ∀ i, avg c (orb Q x i * orb Q x (i+1) * orb Q x (i+2)) = 0

theorem orbit_shift {c x : V L w} (h : LowMoments Q c x) (a b : L) :
    LowMoments Q c (affineV a b x) := by
  have he (i : Fin 5) : orb Q (affineV a b x) i =
      affineV (conjugate Q L i.val a) (conjugate Q L i.val b) (orb Q x i) := by
    funext j
    simp [orb,affineV]
  refine ⟨h.zero,?_,?_,?_⟩
  · intro i
    rw [he]
    simp [affineV,h.one,h.zero]
  · intro i j hij
    rw [he,he]
    exact affine_pair _ _ _ _ h.zero (h.one _) (h.one _) (h.two i j hij)
  intro i
  rw [he,he,he]
  exact affine_triple _ _ _ _ _ _ h.zero (h.one _) (h.one _) (h.one _)
    (h.two _ _ (by omega)) (h.two _ _ (by omega)) (h.two _ _ (by omega)) (h.three i)

theorem moment_orbit [Algebra K Q] [Algebra K L] [IsScalarTower K Q L]
    {v : L → K} (x : V L w) (c : V L w)
    (hc : ∀ g : L → L, vanishes v g → avg c (g ∘ x) = 0)
    (hd : finrank Q L = 5)
    (h0 : rotated Q v (∅ : Finset (Fin 5)))
    (h1 : rotated Q v ({0} : Finset (Fin 5)))
    (h2 : rotated Q v ({0,1} : Finset (Fin 5)))
    (h3 : rotated Q v ({0,2} : Finset (Fin 5)))
    (h4 : rotated Q v ({0,1,2} : Finset (Fin 5))) : LowMoments Q c x := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Function.comp_def,Pi.one_def] using hc _ h0
  · intro i
    unfold orb; simpa [Function.comp_def] using hc _ (rotate hd h1 i)
  · have h₁ (i) : avg c (orb Q x i * orb Q x (i+1)) = 0 := by
      simpa [orb,Function.comp_def,Pi.mul_def,show ∀ i : Fin 5, i ≠ i+1 by decide] using
        hc _ (rotate hd h2 i)
    have h₂ (i) : avg c (orb Q x i * orb Q x (i+2)) = 0 := by
      simpa [orb,Function.comp_def,Pi.mul_def,show ∀ i : Fin 5, i ≠ i+2 by decide] using
        hc _ (rotate hd h3 i)
    intro i j h
    have hi : j=i+1 ∨ j=i+2 ∨ i=j+1 ∨ i=j+2 := by omega
    rcases hi with rfl|rfl|rfl|rfl
    · exact h₁ _
    · exact h₂ _
    · rw [mul_comm]; exact h₁ _
    · rw [mul_comm]; exact h₂ _
  intro i
  simpa [orb,Function.comp_def,Pi.mul_def,mul_assoc,show ∀ i : Fin 5, i ≠ i+1 by decide,
    show ∀ i : Fin 5, i ≠ i+2 by decide] using hc _ (rotate hd h4 i)

def affineSpan5 (Q : Type) [Field Q] [Fintype Q] [Algebra Q L] (x : V L w) :=
  Submodule.span L (insert (1 : V L w) (Set.range (orb Q x)))

omit [Fintype Q] [Algebra Q L] [Fintype L] in
theorem weighted_refl (c : V L w) : (weighted c).IsRefl :=
  fun x y h => (weighted_symm c y x).trans h

omit [Fintype Q] [Algebra Q L] [Fintype L] in
theorem weighted_linear (c : V L w) (x : V L w)
    {s : Set (V L w)} (h : ∀ y ∈ s, weighted c x y = 0) :
    ∀ y ∈ Submodule.span L s, weighted c x y = 0 := by
  have hle : Submodule.span L s ≤ LinearMap.ker (weighted c x) := Submodule.span_le.mpr h
  exact fun _ hy => hle hy

theorem low_isotropic {x c : V L w} (hw : w ≤ 6) (hw' : 0 < w)
    (hc : ∀ i, c i ≠ 0) (hfix : ∀ i, c i ∈ Set.range (algebraMap Q L)) (hm : LowMoments Q c x) :
    ∀ y ∈ affineSpan5 Q x, ∀ z ∈ affineSpan5 Q x, weighted c y z = 0 := by
  have hdiag : ∃ i, weighted c (orb Q x i) (orb Q x i) = 0 := by
    by_contra! h
    have hind := linearIndependent_of_iIsOrtho (B := weighted c) (v := orb Q x)
      (fun i j hij => (avg_pair _ _ _).symm.trans (hm.two i j hij)) h
    have hle : Submodule.span L (Set.range (orb Q x)) ≤ perp c := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      rw [SetLike.mem_coe,perp_mem,← avg_apply]
      exact hm.one i
    have ho : (1 : V L w) ≠ 0 := by
      intro he
      have hh := congrFun he ⟨0,hw'⟩
      exact one_ne_zero hh
    have hd : finrank L (perp c) = w-1 := by
      rw [perp,finrank_orthogonal (weighted_nondeg hc),finrank_span_singleton ho]
      simp [V]
    have heq := Submodule.eq_of_le_of_finrank_le hle (by
      rw [hd,finrank_span_eq_card hind,Fintype.card_fin]; omega)
    have hm' : (1 : V L w) ∈ Submodule.span L (Set.range (orb Q x)) := by
      rw [heq,perp_mem,←avg_apply]
      exact hm.zero
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hm'
    have hzero (i) : a i = 0 := by
      have hv := congrArg (weighted c (orb Q x i)) ha
      rw [map_sum,sum_eq_single i,weighted_symm _ _ 1,map_smul,smul_eq_mul] at hv
      · exact (mul_eq_zero.mp (hv.trans (hm.one i))).resolve_right (h i)
      · intro j _ hn
        rw [map_smul,←avg_pair,hm.two i j (Ne.symm hn),smul_zero]
      · simp
    simp [hzero] at ha
    exact ho ha.symm
  obtain ⟨i,hi⟩ := hdiag
  have hmul (j : Fin 5) :
      weighted c (orb Q x j) (orb Q x j) = conjugate Q L j.val (weighted c x x) := by
    rw [weighted_apply,weighted_apply,map_sum]
    refine sum_congr rfl fun t _ => ?_
    have he : conjugate Q L j.val (c t) = c t := by
      obtain ⟨u,hu⟩ := hfix t
      rw [←hu,AlgEquiv.commutes]
    simp [orb,he]
  have hxx : weighted c x x = 0 := (conjugate Q L i.val).injective
    ((hmul i).symm.trans (hi.trans (map_zero _).symm))
  let s := insert (1 : V L w) (Set.range (orb Q x))
  have hbase (y) (hy : y ∈ s) (z) (hz : z ∈ s) : weighted c y z = 0 := by
    rcases hy with rfl|⟨j,rfl⟩ <;> rcases hz with rfl|⟨k,rfl⟩
    · exact hm.zero
    · exact hm.one k
    · rw [weighted_symm]; exact hm.one j
    by_cases h : j = k
    · subst k; rw [hmul,hxx,map_zero]
    exact (avg_pair _ _ _).symm.trans (hm.two _ _ h)
  intro y hy
  apply weighted_linear
  intro z hz
  rw [weighted_symm]
  exact weighted_linear _ _ (hbase z hz) y hy

theorem low_dim {x c : V L w} (hc : ∀ i, c i ≠ 0)
    (h : ∀ y ∈ affineSpan5 Q x, ∀ z ∈ affineSpan5 Q x, weighted c y z = 0) :
    finrank L (affineSpan5 Q x) ≤ w/2 := by
  have hle : affineSpan5 Q x ≤ (weighted c).orthogonal (affineSpan5 Q x) :=
    fun y hy z hz => h z hz y hy
  have hi := Submodule.finrank_mono hle
  rw [finrank_orthogonal (weighted_nondeg hc)] at hi
  rw [show finrank L (V L w) = w by simp [V]] at hi
  omega

/-- A non-fixed normalized coordinate supplies a pivot off the affine
line through zero and one. The span bound then forces six locations. -/
theorem plane_coords {x : V L w}
    (hw : w ≤ 6) (h : finrank L (affineSpan5 Q x) ≤ w/2)
    (i0 i1 j : Fin w) (hx0 : x i0 = 0) (hx1 : x i1 = 1)
    (hj : x j ∉ Set.range (algebraMap Q L)) :
    w = 6 ∧ ∃ a b : V L w, a ∈ affineSpan5 Q x ∧ b ∈ affineSpan5 Q x ∧
      a i0 = 0 ∧ b i0 = 0 ∧ a i1 = 1 ∧ b i1 = 0 ∧ b j = 1 ∧
      ∀ i, orb Q x i = a + (orb Q x i j) • b := by
  let T := affineSpan5 Q x
  let y := orb Q x 1
  have hy : y j ≠ x j := by
    intro he
    apply hj
    apply frob_fixed
    simpa [y,orb,conjugate_exp] using he
  let b := (y j - x j)⁻¹ • (y - x)
  let a := x - x j • b
  have hb0 : b i0 = 0 := by simp [b,y,orb,hx0]
  have hb1 : b i1 = 0 := by simp [b,y,orb,hx1]
  have hbj : b j = 1 := by simp [b,inv_mul_cancel₀ (sub_ne_zero.mpr hy)]
  have ha0 : a i0 = 0 := by simp [a,hb0,hx0]
  have ha1 : a i1 = 1 := by simp [a,hb1,hx1]
  have haj : a j = 0 := by simp [a,hbj]
  have hT1 : (1 : V L w) ∈ T := Submodule.subset_span (Set.mem_insert _ _)
  have hT (i) : orb Q x i ∈ T :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hx : x ∈ T := hT 0
  have hb : b ∈ T := T.smul_mem _ (T.sub_mem (hT 1) hx)
  have ha : a ∈ T := T.sub_mem hx (T.smul_mem _ hb)
  let f : Fin 3 → V L w := ![1,a,b]
  have hf (c : V L 3) : ∑ i, c i • f i = c 0 • (1 : V L w) + c 1 • a + c 2 • b := by
    simp [Fin.sum_univ_three,f]
  have hi : LinearIndependent L f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [hf] at hc
    have h0 : c 0 = 0 := by simpa [ha0,hb0] using congrFun hc i0
    have h1 : c 1 = 0 := by simpa [ha1,hb1,h0] using congrFun hc i1
    have h2 : c 2 = 0 := by simpa [haj,hbj,h0] using congrFun hc j
    fin_cases i <;> assumption
  have hsub : Submodule.span L (Set.range f) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hT1
    · exact ha
    · exact hb
  have hd' : finrank L (Submodule.span L (Set.range f)) = 3 := by
    rw [finrank_span_eq_card hi,Fintype.card_fin]
  have ht := Submodule.finrank_mono hsub
  change finrank L T ≤ w/2 at h
  have he := Submodule.eq_of_le_of_finrank_le hsub (by omega)
  refine ⟨by omega,a,b,ha,hb,ha0,hb0,ha1,hb1,hbj,?_⟩
  intro i
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp
    (show orb Q x i ∈ Submodule.span L (Set.range f) by rw [he];exact hT i)
  rw [hf] at hc
  have h0 : c 0 = 0 := by simpa [ha0,hb0,orb,hx0] using congrFun hc i0
  have h1 : c 1 = 1 := by simpa [ha1,hb1,h0,orb,hx1] using congrFun hc i1
  have h2 : c 2 = orb Q x i j := by simpa [haj,hbj,h0] using congrFun hc j
  simpa [h0,h1,h2] using hc.symm


omit [Fintype Q] [Fintype L] [Algebra Q L] in
theorem triple_expand (a b : V L w) (u v z : L) :
    (a + u • b) * (a + v • b) * (a + z • b) =
    a^3 + (u+v+z) • (a^2*b) + (u*v+v*z+u*z) • (a*b^2) + (u*v*z) • b^3 := by
  funext i
  simp
  ring

theorem cubic_zero {x c a b : V L w} (hm : LowMoments Q c x)
    {t : V L 5} (ht : Function.Injective t) (he : ∀ i, orb Q x i = a + t i • b) :
    avg c (a^3) = 0 ∧ avg c (a^2*b) = 0 ∧ avg c (a*b^2) = 0 ∧ avg c (b^3) = 0 := by
  let u : V L 4 := ![avg c (a^3),avg c (a^2*b),avg c (a*b^2),avg c (b^3)]
  have hu : u = 0 := by
    apply cycle_kernel ht
    intro i
    have h := hm.three i
    rw [he,he,he,triple_expand,map_add,map_add,map_add,map_smul,map_smul,map_smul] at h
    simpa [cycleRow,dotProduct,Fin.sum_univ_four,u] using h
  exact ⟨congrFun hu 0,congrFun hu 1,congrFun hu 2,congrFun hu 3⟩

omit [Fintype Q] [Fintype L] [Algebra Q L] in
theorem plane_vanish {c a b : V L w}
    (hm : ∀ m n : ℕ, m+n ≤ 3 → avg c (a^m*b^n) = 0)
    (p : MvPolynomial (Fin 2) L) (hp : p.totalDegree ≤ 3) :
    ∑ i, c i * MvPolynomial.eval ![a i, b i] p = 0 := by
  simp_rw [MvPolynomial.eval_eq',Fin.prod_univ_two,Matrix.cons_val_one,Matrix.cons_val_zero,
    mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro d hd
  have h := (MvPolynomial.le_totalDegree hd).trans hp
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at h
  have h' := hm _ _ h
  rw [avg_apply] at h'
  simp only [Pi.mul_apply,Pi.pow_apply] at h'
  simp_rw [mul_left_comm _ (p.coeff d),←mul_sum,h',mul_zero]

theorem no_plane {x c : V L 6} (hd : finrank Q L = 5)
    (hc : ∀ i, c i ≠ 0) (hfix : ∀ i, c i ∈ Set.range (algebraMap Q L))
    (hm : LowMoments Q c x) (hi : Function.Injective x)
    (h₄ : x 4 = 1) (h₅ : x 5 = 0) (j : Fin 6) (hj : x j ∉ Set.range (algebraMap Q L)) :
    False := by
  have ho := low_isotropic (by decide) (by decide) hc hfix hm
  obtain ⟨_,a,b,ha,hb,ha0,hb0,ha1,hb1,hbj,he⟩ :=
    plane_coords (by decide) (low_dim hc ho) 5 4 j h₅ h₄ hj
  have ht : Function.Injective (fun i => orb Q x i j) := frob_conjugates (by decide) hd hj
  obtain ⟨ha3,ha2b,hab2,hb3⟩ := cubic_zero hm ht he
  have h1 : (1 : V L 6) ∈ affineSpan5 Q x := Submodule.subset_span (Set.mem_insert _ _)
  have ha' : avg c a = 0 := ho _ h1 _ ha
  have hb' : avg c b = 0 := ho _ h1 _ hb
  have ha2 : avg c (a^2) = 0 := by rw [sq,avg_pair];exact ho _ ha _ ha
  have hb2 : avg c (b^2) = 0 := by rw [sq,avg_pair];exact ho _ hb _ hb
  have hab : avg c (a*b) = 0 := by rw [avg_pair];exact ho _ ha _ hb
  have hp (m n : ℕ) (h : m+n ≤ 3) : avg c (a^m*b^n) = 0 := by
    have hmn : (m=0 ∧ n=0) ∨ (m=0 ∧ n=1) ∨ (m=0 ∧ n=2) ∨ (m=0 ∧ n=3) ∨
        (m=1 ∧ n=0) ∨ (m=1 ∧ n=1) ∨ (m=1 ∧ n=2) ∨ (m=2 ∧ n=0) ∨ (m=2 ∧ n=1) ∨
        (m=3 ∧ n=0) := by omega
    rcases hmn with h|h|h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;>
      simp only [pow_zero,pow_one,one_mul,mul_one,hm.zero,ha',hb',ha2,hb2,hab,ha3,ha2b,hab2,hb3]
  let P (i : Fin 6) : Plane L := ![a i,b i]
  have hP : Function.Injective P := by
    intro i k h
    have h₁ : a i = a k := congrFun h 0
    have h₂ : b i = b k := congrFun h 1
    apply hi
    change orb Q x 0 i = orb Q x 0 k
    rw [he 0]
    simp [h₁,h₂]
  obtain ⟨p,hp',hn⟩ := planar_cubic P c hP hc (by simp [P,ha1,hb1])
    (by funext m; fin_cases m <;> simp [P,ha0,hb0]) ⟨j,by simp [P,hbj]⟩
  exact hn (plane_vanish hp p hp')

theorem low_fixed {x c : V L w} (hd : finrank Q L = 5)
    (hw : w ≤ 6) (hw' : 2 ≤ w) (hc : ∀ i, c i ≠ 0)
    (hfix : ∀ i, c i ∈ Set.range (algebraMap Q L)) (hm : LowMoments Q c x)
    (hi : Function.Injective x) (h0 : x ⟨w-1,by omega⟩ = 0) (h1 : x ⟨w-2,by omega⟩ = 1) :
    ∀ j, x j ∈ Set.range (algebraMap Q L) := by
  intro j
  by_contra hj
  have ho := low_isotropic hw (by omega) hc hfix hm
  have hw6 := (plane_coords hw (low_dim hc ho) _ _ j h0 h1 hj).1
  subst w
  exact no_plane hd hc hfix hm hi h1 h0 j hj

end InfoTheory.PaperProofs.LinearFccStructuralGaps
end
