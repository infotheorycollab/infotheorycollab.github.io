module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Serre
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus

open Finset Polynomial
variable {K : Type*} [Field K] [DecidableEq K] {Z A : Finset K} {m N q : ℕ}

/-- Z consists of whole cosets of a cyclic subgroup of order m. A is the set
of m-th powers of representatives. The cardinal equality expresses fullness. -/
structure Orbit (q m N : ℕ) (Z A : Finset K) : Prop where
  mpos : 0 < m
  index : m*N = q+1
  size : Z.card = m*A.card
  full : Z.image (·^m) = A
  norm : ∀ z ∈ Z, z^(q+1) = 1
  away : 1 ∉ Z
  generator : ∃ h : K, IsPrimitiveRoot h m

omit [DecidableEq K] in
theorem nz {z : K} (hz : z^(q+1) = 1) : z ≠ 0 := by
  rintro rfl
  simp at hz

omit [DecidableEq K] in
theorem inverse {z : K} (hz : z^(q+1) = 1) : z^q = z⁻¹ := by
  apply mul_right_cancel₀ (nz hz)
  rw [← pow_succ,hz,inv_mul_cancel₀ (nz hz)]

theorem Orbit.mem (h : Orbit q m N Z A) {z : K} (hz : z ∈ Z) : z^m ∈ A :=
  h.full ▸ mem_image_of_mem _ hz

theorem Orbit.factor (h : Orbit q m N Z A) :
    Lagrange.nodal Z id = (Lagrange.nodal A id).comp (X^m) := by
  have hu : (X^m : K[X]).natDegree ≠ 0 := by rw [natDegree_X_pow]; exact h.mpos.ne'
  have hm : ((Lagrange.nodal A id).comp (X^m)).Monic := by
    rw [Monic,leadingCoeff_comp hu,show (Lagrange.nodal A id).leadingCoeff = 1 from
      Lagrange.nodal_monic,leadingCoeff_X_pow,one_pow,one_mul]
  apply Polynomial.eq_of_degree_le_of_eval_finset_eq Z
  · exact Lagrange.degree_nodal.le
  · rw [Lagrange.degree_nodal,degree_eq_natDegree hm.ne_zero,natDegree_comp,
      Lagrange.natDegree_nodal,natDegree_X_pow,h.size,mul_comm]
  · exact Lagrange.nodal_monic.trans hm.symm
  intro z hz
  rw [show eval z (Lagrange.nodal Z id) = 0 from Lagrange.eval_nodal_at_node (v := id) hz,
    eval_comp,eval_pow,eval_X]
  exact (Lagrange.eval_nodal_at_node (v := id) (h.mem hz)).symm

theorem Orbit.fiber (h : Orbit q m N Z A) {z : K} (hz : z^m ∈ A) : z ∈ Z := by
  by_contra hu
  have he := Lagrange.eval_nodal_not_at_node (s := Z) (v := id) (x := z)
    (fun y hy => show z ≠ y from fun he => hu (he ▸ hy))
  rw [h.factor,eval_comp,eval_pow,eval_X] at he
  exact he (Lagrange.eval_nodal_at_node (v := id) hz)

theorem Orbit.derivative (h : Orbit q m N Z A) {z : K} (hz : z ∈ Z) :
    lagProd Z z = m * z^(m-1) * lagProd A (z^m) := by
  have hd (U : Finset K) (x : K) (hx : x ∈ U) :
      (Polynomial.derivative (Lagrange.nodal U id)).eval x = lagProd U x := by
    simpa [lagProd,Lagrange.eval_nodal] using Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hx
  rw [← hd Z z hz,h.factor,derivative_comp,derivative_X_pow,eval_mul,eval_mul,eval_C,
    eval_pow,eval_X,eval_comp,eval_pow,eval_X,hd _ _ (h.mem hz)]

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra F K]

def coord (i z : K) : F := Function.invFun (algebraMap F K) (i*(z+1)/(z-1))

omit [DecidableEq F] in
omit [DecidableEq K] in
omit [Algebra F K] in
omit [Field F] in
theorem imaginary (hq : Fintype.card F % 4 = 3) {i : K} (hi : i^2 = -1) :
    i^Fintype.card F = -i := by
  rw [show Fintype.card F = 4*(Fintype.card F/4)+2+1 by omega,pow_succ,pow_add,pow_mul,
    show i^4 = 1 by rw [show 4 = 2*2 by decide,pow_mul,hi]; norm_num,
    one_pow,one_mul,hi,neg_one_mul]

omit [DecidableEq F] in
theorem coord_map (hq : Fintype.card F % 4 = 3) {i z : K} (hi : i^2 = -1)
    (hz : z^(Fintype.card F+1) = 1) (hu : z ≠ 1) :
    algebraMap F K (coord F i z) = i*(z+1)/(z-1) := by
  let y := i*(z+1)/(z-1)
  have he : y ^ Fintype.card F = y := by
    change FiniteField.frobeniusAlgHom F K (i*(z+1)/(z-1)) = _
    rw [map_div₀,map_mul,map_add,map_sub,map_one]
    simp only [FiniteField.coe_frobeniusAlgHom]
    rw [inverse hz,imaginary F hq hi]
    have := nz hz
    have := sub_ne_zero.mpr hu
    have hm : z⁻¹-1 ≠ 0 := sub_ne_zero.mpr (mt inv_eq_one.mp hu)
    unfold y
    field_simp
    ring
  have hmem : y ∈ basePoints F K := by
    by_contra hy
    have hh := Lagrange.eval_nodal_not_at_node (s := basePoints F K) (v := id) (x := y)
      (fun x hx => show y ≠ x from fun hx' => hy (hx' ▸ hx))
    rw [base_nodal,eval_sub,eval_pow,eval_X,he,sub_self] at hh
    contradiction
  obtain ⟨x,_,hx⟩ := mem_image.mp hmem
  exact Function.invFun_eq ⟨x,hx⟩

omit [DecidableEq F] in
omit [DecidableEq K] in
theorem two_ne (hq : Fintype.card F % 4 = 3) : (2 : K) ≠ 0 := by
  have h2 : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_of_char_two h
    omega
  have h : (2:F) ≠ 0 := by
    intro he
    apply Ring.neg_one_ne_one_of_char_ne_two h2
    rw [neg_eq_iff_add_eq_zero,one_add_one_eq_two]
    exact he
  simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr h

omit [DecidableEq F] in
theorem difference (hq : Fintype.card F % 4 = 3) {i z y : K} (hi : i^2 = -1)
    (hz : z^(Fintype.card F+1)=1) (hy : y^(Fintype.card F+1)=1) (hu : z ≠ 1) (hv : y ≠ 1) :
    algebraMap F K (coord F i z - coord F i y) =
      -2*i*(z-y)/((z-1)*(y-1)) := by
  rw [map_sub,coord_map F hq hi hz hu,coord_map F hq hi hy hv]
  have := sub_ne_zero.mpr hu
  have := sub_ne_zero.mpr hv
  field_simp
  ring

omit [DecidableEq F] in
theorem Orbit.inj (h : Orbit (Fintype.card F) m N Z A)
    (hq : Fintype.card F % 4 = 3) {i : K} (hi : i^2 = -1) :
    Set.InjOn (coord F i) Z := by
  intro z hz y hy he
  have hh := difference F hq hi (h.norm _ hz) (h.norm _ hy)
    (fun e => h.away (e ▸ hz)) (fun e => h.away (e ▸ hy))
  rw [he,sub_self,map_zero] at hh
  have hi' : i ≠ 0 := by intro e; simp [e] at hi
  have hz' : z ≠ 1 := fun e => h.away (e ▸ hz)
  have hy' : y ≠ 1 := fun e => h.away (e ▸ hy)
  by_contra hv
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (two_ne F hq)) hi')
    (sub_ne_zero.mpr hv)) (mul_ne_zero (sub_ne_zero.mpr hz') (sub_ne_zero.mpr hy'))) hh.symm


theorem Orbit.transform (h : Orbit (Fintype.card F) m N Z A)
    (hq : Fintype.card F % 4 = 3) (hn : 2 ≤ Z.card) {i : K} (hi : i^2 = -1)
    {z : K} (hz : z ∈ Z) :
    algebraMap F K (lagProd (Z.image (coord F i)) (coord F i z)) =
      ((-2*i)^(Z.card-1) / ∏ y ∈ Z, (y-1)) * lagProd Z z / (z-1)^(Z.card-2) := by
  have hu := h.inj F hq hi
  have he : (Z.image (coord F i)).erase (coord F i z) = (Z.erase z).image (coord F i) := by
    apply Subset.antisymm (erase_image_subset_image_erase _ _ _)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨fun he => h1 (hu h2 hz he),mem_image_of_mem _ h2⟩
  have hl (x) (hx : x ∈ Z) : x ≠ 1 := fun he => h.away (he ▸ hx)
  unfold lagProd
  rw [he,prod_image (hu.mono (erase_subset _ _)),map_prod]
  rw [prod_congr rfl (show ∀ y ∈ Z.erase z,
    algebraMap F K (coord F i z - coord F i y) = -2*i*(z-y)/((z-1)*(y-1)) from
      fun y hy => difference F hq hi (h.norm z hz) (h.norm y (mem_erase.mp hy).2)
        (hl z hz) (hl y (mem_erase.mp hy).2)),prod_div_distrib,prod_mul_distrib,prod_mul_distrib (f := fun _ => z-1),
    prod_const,prod_const,card_erase_of_mem hz,← mul_prod_erase Z (fun y => y-1) hz]
  rw [show Z.card-1 = Z.card-2+1 by omega,pow_succ (z-1)]
  rw [div_mul_eq_mul_div,div_div]; ring

omit [DecidableEq F] in
omit [DecidableEq K] in
theorem minus_power {z : K} (hz : z^(Fintype.card F+1) = 1) (hu : z ≠ 1) :
    (z-1)^(Fintype.card F-1) = -z⁻¹ := by
  have he := map_sub (FiniteField.frobeniusAlgHom F K) z 1
  rw [map_one] at he
  simp only [FiniteField.coe_frobeniusAlgHom] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hu)
  rw [← pow_succ,Nat.sub_add_cancel Fintype.card_pos,he,inverse hz]
  have := nz hz
  field_simp
  ring

omit [Algebra F K] in
omit [DecidableEq K] in
theorem sign_eq (hq : Fintype.card F % 4 = 3) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    quadraticChar F x = quadraticChar F y ↔ x^(Fintype.card F/2) = y^(Fintype.card F/2) := by
  have h2 : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_of_char_two h
    omega
  constructor
  · intro he
    rw [← quadraticChar_eq_pow_of_char_ne_two' h2,← quadraticChar_eq_pow_of_char_ne_two' h2,he]
  intro he
  rw [quadraticChar_eq_pow_of_char_ne_two h2 hx,quadraticChar_eq_pow_of_char_ne_two h2 hy,he]

def exponent (q m n : ℕ) := (m-1)*(q/2)+(n-2)/2

theorem Orbit.scalar (h : Orbit (Fintype.card F) m N Z A)
    (hq : Fintype.card F % 4 = 3) (hn : 2 ≤ Z.card) (he : Even Z.card) {i : K} (hi : i^2 = -1) :
    ∃ b : K, b ≠ 0 ∧ ∀ z ∈ Z,
      algebraMap F K (lagProd (Z.image (coord F i)) (coord F i z) ^ (Fintype.card F/2)) =
        b * (z ^ exponent (Fintype.card F) m Z.card * lagProd A (z^m) ^ (Fintype.card F/2)) := by
  let k := Fintype.card F/2
  let d := (Z.card-2)/2
  let b := (((-2*i)^(Z.card-1) / ∏ y ∈ Z, (y-1)) * m)^k / (-1)^d
  have hs (z) (hz : z ∈ Z) :
      algebraMap F K (lagProd (Z.image (coord F i)) (coord F i z) ^ k) =
        b * (z ^ exponent (Fintype.card F) m Z.card * lagProd A (z^m) ^ k) := by
    have hu : z ≠ 1 := fun he => h.away (he ▸ hz)
    have ht : (Z.card-2)*k = (Fintype.card F-1)*d := by
      have h1 : Fintype.card F-1 = 2*k := by unfold k; omega
      have h2 : Z.card-2 = 2*d := by unfold d; rw [Nat.even_iff] at he; omega
      rw [h1,h2]
      ring
    rw [map_pow,h.transform F hq hn hi hz,h.derivative hz,div_pow,
      ← pow_mul (z-1),ht,pow_mul,minus_power F (h.norm _ hz) hu]
    unfold b exponent
    rw [show -z⁻¹ = (-1)*z⁻¹ by ring,mul_pow (-1:K),inv_pow,pow_add,pow_mul z (m-1)]
    simp only [mul_pow]
    change _ = _ * ((z^(m-1)) ^ k * z^d * lagProd A (z^m)^k)
    have := nz (h.norm _ hz)
    field_simp
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by omega)
  refine ⟨b,?_,hs⟩
  intro hb
  have hm := hs z hz
  rw [hb,zero_mul] at hm
  exact pow_ne_zero _ (lag_ne _ _) ((map_eq_zero_iff _ (algebraMap F K).injective).mp hm)

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus
