import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.RationalArc
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicTransport
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Intervals
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ShortSeven
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ConicFree
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.CubicFrame

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {D n : ℕ} {Q : Plane F}

def pole : Fin 3 → F := ![0,0,1]

/-- Apply the homogeneous support calculation to the generic point. -/
lemma order_le (hq : Q.IsHomogeneous D) (hn : Q ≠ 0) (m) (hm : m ∈ Q.support) :
    mvPolyMult Q pole ≤ m 0 + m 1 := by
  let E := FractionRing (Plane F)
  let φ := algebraMap F E
  let j := algebraMap (Plane F) E
  let f (i : Fin 3) : Binary E := C (j (X i))
  have he (R : Plane F) : aeval f (MvPolynomial.map φ R) = C (j R) := by
    induction R using MvPolynomial.induction_on with
    | C r =>
      have h : j (C r) = φ r := by
        exact (IsScalarTower.algebraMap_apply F (Plane F) E r).symm
      simp [h]
    | add p q h k => simp only [map_add,h,k]
    | mul_X p i h => simp only [map_mul,aeval_X,map_X,h,f]
  have hne : aeval f (MvPolynomial.map φ Q) ≠ 0 := by
    rw [he]
    exact C_ne_zero.mpr ((map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr hn)
  have ha := (pullback_expansion _ (hq.map φ) f hne pole 1 1
    (by simp) (by simp) (by rw [Matrix.one_mulVec];rfl)).1
  have hp : (pole : Fin 3 → E) = φ ∘ (pole : Fin 3 → F) := by ext i;fin_cases i <;> simp [pole]
  rw [linSubst_one,support_map_of_injective _ φ.injective,hp,mult_map] at ha
  exact ha m hm

lemma pow_order {g : Plane F} (hg : g ≠ 0) (p : Fin 3 → F) (a : ℕ) :
    a * mvPolyMult g p ≤ mvPolyMult (g^a) p := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,mvPolyMult_mul (pow_ne_zero _ hg) hg,Nat.succ_mul]
    omega

lemma order_iff (hq : Q.IsHomogeneous D) (hn : Q ≠ 0) :
    n ≤ mvPolyMult Q pole ↔ ∀ m ∈ Q.support, n ≤ m 0 + m 1 := by
  refine ⟨fun h m hm => h.trans (order_le hq hn m hm),?_⟩
  intro h
  have he : Q = ∑ m ∈ Q.support, monomial m (Q.coeff m) := Q.as_sum
  conv_rhs => rw [he]
  refine le_mvPolyMult_sum _ _ _ _ (he ▸ hn) fun m hm _ => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
  have hp (i : Fin 3) (hi : i ≠ 2) :
      m i ≤ mvPolyMult ((X i : Plane F)^m i) pole := by
    have hz := (mvPolyMult_pos_iff (p := pole) (X_ne_zero (R:=F) i)).mpr
      (by fin_cases i <;> simp [pole] at hi ⊢)
    exact (Nat.le_mul_of_pos_right _ hz).trans (pow_order (X_ne_zero _) _ _)
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have hx (i : Fin 3) : (X i : Plane F) ^ m i ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [mvPolyMult_mul (C_ne_zero.mpr (mem_support_iff.mp hm))
      (mul_ne_zero (mul_ne_zero (hx 0) (hx 1)) (hx 2)),
    mvPolyMult_mul (mul_ne_zero (hx 0) (hx 1)) (hx 2),mvPolyMult_mul (hx 0) (hx 1)]
  have := h m hm
  omega

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {D n : ℕ}

abbrev Idx (n : ℕ) := Σ j : Fin n, Fin (j.val+1)
abbrev H (F : Type) [Field F] (D : ℕ) := ↥(homogeneousSubmodule (Fin 3) F D)

scoped instance finiteH : Module.Finite F (H F D) := .of_fg (homogeneousSubmodule_fg _ _ _)

lemma twice (n : ℕ) : Fintype.card (Idx n) * 2 = n * (n + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    mul_one,Fin.sum_univ_eq_sum_range (fun i => i),add_mul,Finset.sum_range_id_mul_two]
  cases n <;> simp <;> ring

def power (D : ℕ) (i : Idx n) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i.2.val + Finsupp.single 1 (i.1.val-i.2.val) + Finsupp.single 2 (D-i.1.val)

lemma power_values (D : ℕ) (i : Idx n) :
    power D i 0 = i.2.val ∧ power D i 0 + power D i 1 = i.1.val ∧
      power D i 2 = D-i.1.val := by
  simp [power];omega

lemma power_inj : Function.Injective (power (n:=n) D) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have ht := (power_values D (⟨i,j⟩ : Idx n)).2.1
  rw [h,(power_values D _).2.1] at ht
  have : k = i := Fin.ext ht
  subst k
  have ht' := (power_values D (⟨i,j⟩ : Idx n)).1
  rw [h,(power_values D _).1] at ht'
  have : l = j := Fin.ext ht'
  subst l;rfl

lemma degree (m : Fin 3 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 := by
  rw [← Fin.sum_univ_three (fun i => m i)]
  exact Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)

lemma indices {P : Plane F} (hp : P.IsHomogeneous D) (m) (hm : m ∈ P.support)
    (hb : m 0 + m 1 < n) : ∃ i : Idx n, power D i = m := by
  have ht := hp (mem_support_iff.mp hm)
  rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl,← Finsupp.degree_eq_weight_one,degree] at ht
  refine ⟨⟨⟨_,hb⟩,⟨m 0,by simp⟩⟩,?_⟩
  ext j; fin_cases j <;> simp [power] <;> omega

def readCoeffs (D n : ℕ) : Plane F →ₗ[F] (Idx n → F) where
  toFun P i := P.coeff (power D i)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma read_inj : Function.Injective ((readCoeffs D (D+1)).comp
    (homogeneousSubmodule (Fin 3) F D).subtype) := by
  rw [injective_iff_map_eq_zero]
  intro P h
  by_contra hn
  obtain ⟨m,hm⟩ := support_nonempty.mpr (show P.val ≠ 0 from fun hz => hn (Subtype.ext hz))
  have hp : P.val.IsHomogeneous D := P.property
  have ht := hp (mem_support_iff.mp hm)
  rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl,← Finsupp.degree_eq_weight_one,degree] at ht
  obtain ⟨i,rfl⟩ := indices (n:=D+1) hp m hm (by omega)
  exact (mem_support_iff.mp hm) (congrFun h i)

lemma read_surj : Function.Surjective ((readCoeffs D (D+1)).comp
    (homogeneousSubmodule (Fin 3) F D).subtype) := by
  intro y
  let P := ∑ i : Idx (D+1), monomial (power D i) (y i)
  have hp : P.IsHomogeneous D := by
    apply IsHomogeneous.sum
    intro i _
    apply isHomogeneous_monomial
    rw [degree,(power_values _ _).2.1,(power_values _ _).2.2]
    omega
  refine ⟨⟨P,hp⟩,?_⟩
  ext i
  change P.coeff (power D i) = y i
  simp [P,coeff_sum,coeff_monomial,power_inj.eq_iff]

lemma dim (F : Type) [Field F] (D : ℕ) : Module.finrank F (H F D) = Fintype.card (Idx (D+1)) := by
  let e := LinearEquiv.ofBijective _ ⟨read_inj (D:=D) (F:=F),read_surj⟩
  exact e.finrank_eq.trans (Module.finrank_fintype_fun_eq_card _)

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {D n K : ℕ} {p : Fin 3 → F}

def frame (hp : p ≠ 0) : Matrix (Fin 3) (Fin 3) F := (coordinates p hp).choose

def loc (hp : p ≠ 0) (D n : ℕ) : H F D →ₗ[F] (Idx n → F) where
  toFun P := readCoeffs D n (linSubst (frame hp) P.val)
  map_add' P R := by simp [linSubst]
  map_smul' c P := by simp [linSubst]

lemma loc_zero (hp : p ≠ 0) (P : H F D) (hn : P.val ≠ 0) :
    loc hp D n P = 0 ↔ n ≤ mvPolyMult P.val p := by
  let T := frame hp
  have ht : T.det ≠ 0 ∧ T.mulVec pole = p := (coordinates p hp).choose_spec
  have ht1 := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr ht.1)
  have ht2 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr ht.1)
  have hQ : linSubst T P.val ≠ 0 := by
    intro h
    have hh := congrArg (linSubst T⁻¹) h
    rw [linSubst_mul,ht1,linSubst_one] at hh
    exact hn (by simpa [linSubst] using hh)
  have hh : (linSubst T P.val).IsHomogeneous D := ConicModel.homogeneous T P.property
  have hm := mvPolyMult_linSubst_eq ht1 ht2 _ pole hn
  rw [ht.2] at hm
  rw [← hm,order_iff hh hQ]
  constructor
  · intro hz m hm
    by_contra! hb
    obtain ⟨i,rfl⟩ := indices hh _ hm hb
    exact (mem_support_iff.mp hm) (congrFun hz i)
  intro h
  ext i
  change (linSubst T P.val).coeff (power D i) = 0
  by_contra hn
  have ht := h _ (mem_support_iff.mpr hn)
  rw [(power_values D i).2.1] at ht
  exact i.1.isLt.not_ge ht

def times (A : Plane F) {a : ℕ} (ha : A.IsHomogeneous a) (he : a+n=D) :
    H F n →ₗ[F] H F D where
  toFun P := ⟨A*P.val,he ▸ ha.mul (show P.val.IsHomogeneous n from P.property)⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

lemma reach (hp : p ≠ 0) {A : Plane F} {a : ℕ} (ha : A.IsHomogeneous a)
    (he : a+n=D) (hz : eval p A ≠ 0) :
    Function.Surjective ((loc hp D (n+1)).comp (times A ha he)) := by
  have hd : Module.finrank F (H F n) = Module.finrank F (Idx (n+1) → F) := by
    rw [dim,Module.finrank_fintype_fun_eq_card]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
  rw [injective_iff_map_eq_zero]
  intro P h
  by_contra hn
  have hP : P.val ≠ 0 := fun hz => hn (Subtype.ext hz)
  have hA : A ≠ 0 := fun h => hz (by simp [h])
  have hu := (loc_zero hp (n:=n+1) (times A ha he P) (mul_ne_zero hA hP)).mp h
  change n+1 ≤ mvPolyMult (A*P.val) p at hu
  have hw := (mvPolyMult_le_totalDegree (p:=p) hP).trans_eq
    ((show P.val.IsHomogeneous n from P.property).totalDegree hP)
  have h0 := mt (mvPolyMult_pos_iff (p:=p) hA).mp hz
  rw [mvPolyMult_mul hA hP] at hu
  omega

variable {x : Fin K → Fin 3 → F} (hx : ∀ i, x i ≠ 0) (hs : ConicModel.Separate x)

def jet (D : ℕ) (m : Fin K → ℕ) : H F D →ₗ[F] ((i : Fin K) → Idx (m i) → F) :=
  LinearMap.pi (fun i => loc (hx i) D (m i))

include hx hs in
lemma separator (i : Fin K) (m : Fin K → ℕ) (h : ∑ j, m j ≤ n) :
    ∃ A : Plane F, A.IsHomogeneous n ∧ eval (x i) A ≠ 0 ∧
      ∀ j, i ≠ j → m j ≤ mvPolyMult A (x j) := by
  have hline (j : Fin K) : ∃ B : Plane F, B.IsHomogeneous 1 ∧ eval (x i) B ≠ 0 ∧
      (i ≠ j → eval (x j) B = 0) := by
    by_cases hij : i = j
    · obtain ⟨u,hu⟩ := Function.ne_iff.mp (hx i)
      exact ⟨X u,isHomogeneous_X _ _,by simpa using hu,fun h => (h hij).elim⟩
    obtain ⟨u,v,hu⟩ := hs i j hij
    exact ⟨X u*C (x j v) - X v*C (x j u),by
        simpa using ((isHomogeneous_X _ u).mul (isHomogeneous_C _ (x j v))).sub
          ((isHomogeneous_X _ v).mul (isHomogeneous_C _ (x j u))),
      by simpa using hu,fun _ => by simp [mul_comm]⟩
  choose B hh hn hz using hline
  let A := (∏ j, B j ^ m j) * B i ^ (n-∑ j,m j)
  have hA : eval (x i) A ≠ 0 := by
    simp only [A,map_mul,map_prod,map_pow]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hn j)) (pow_ne_zero _ (hn i))
  refine ⟨A,?_,hA,?_⟩
  · have hp : (∏ j, B j ^ m j).IsHomogeneous (∑ j, m j) := by
      apply IsHomogeneous.prod
      intro j _
      simpa using (hh j).pow (m j)
    simpa [Nat.add_sub_of_le h] using hp.mul ((hh i).pow (n-∑ j,m j))
  intro j hj
  have hB : B j ≠ 0 := fun h => hn j (by simp [h])
  have ht := (mvPolyMult_pos_iff hB).mpr (hz j hj)
  have hd : B j ^ m j ∣ A := dvd_mul_of_dvd_left
    (Finset.dvd_prod_of_mem (fun k => B k^m k) (Finset.mem_univ j)) _
  obtain ⟨R,hr⟩ := hd
  have hr' : R ≠ 0 := fun hz => hA (by rw [hr,hz,mul_zero,map_zero])
  rw [hr,mvPolyMult_mul (pow_ne_zero _ hB) hr']
  exact ((Nat.le_mul_of_pos_right _ ht).trans (pow_order hB _ _)).trans (Nat.le_add_right _ _)

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {D n K : ℕ} {x : Fin K → Fin 3 → F}
  (hx : ∀ i, x i ≠ 0) (hs : ConicModel.Separate x)

include hs in
lemma jet_surj (m : Fin K → ℕ) (hd : 2 * ∑ j,m j ≤ D) :
    Function.Surjective (jet hx D m) := by
  intro y
  have hloc (i : Fin K) : ∃ P : H F D,
      loc (hx i) D (m i) P = y i ∧ ∀ j, i ≠ j → loc (hx j) D (m j) P = 0 := by
    by_cases hz : m i = 0
    · refine ⟨0,?_,fun _ _ => map_zero _⟩
      ext a
      have := a.1.isLt
      omega
    let n := m i - 1
    have hn : n+1 = m i := by unfold n;omega
    have hi : m i ≤ ∑ j,m j := Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    obtain ⟨A,ha,ha',ha''⟩ := separator hx hs (n:=D-n) i m (by omega)
    have he : D-n+n = D := by omega
    have hr := reach (hx i) ha he ha'
    have hh : Function.Surjective ((loc (hx i) D (m i)).comp (times A ha he)) := by
      rw [← hn];exact hr
    obtain ⟨P,hP⟩ := hh (y i)
    refine ⟨_,hP,?_⟩
    intro j hj
    by_cases hp : P.val = 0
    · have : P = 0 := Subtype.ext hp
      rw [this,map_zero,map_zero]
    have ha0 : A ≠ 0 := fun h => ha' (by rw [h,map_zero])
    apply (loc_zero _ _ (mul_ne_zero ha0 hp)).mpr
    change m j ≤ mvPolyMult (A*P.val) _
    rw [mvPolyMult_mul ha0 hp]
    exact (ha'' j hj).trans (Nat.le_add_right _ _)
  choose P hp h0 using hloc
  refine ⟨∑ i,P i,?_⟩
  ext i : 1
  change loc (hx i) D (m i) (∑ j,P j) = y i
  rw [map_sum,Finset.sum_eq_single i,hp]
  · exact fun j _ hj => h0 j i hj
  · simp

abbrev Van (D : ℕ) (m : Fin K → ℕ) := ↥(LinearMap.ker (jet hx D m))

lemma jet_zero (m : Fin K → ℕ) (P : H F D) (hn : P.val ≠ 0) :
    P ∈ LinearMap.ker (jet hx D m) ↔ ∀ i, m i ≤ mvPolyMult P.val (x i) := by
  rw [LinearMap.mem_ker,funext_iff]
  exact forall_congr' fun i => loc_zero (hx i) P hn

lemma dim_lower (D : ℕ) (m : Fin K → ℕ) :
    (D+1)*(D+2) ≤ Module.finrank F (Van hx D m) * 2 + ∑ i,m i*(m i+1) := by
  have h := (jet hx D m).finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range (jet hx D m))
  rw [dim] at h
  rw [Module.finrank_pi_fintype] at hr
  simp only [Module.finrank_fintype_fun_eq_card] at hr
  rw [← twice (D+1),← h]
  simp_rw [← twice,← Finset.sum_mul]
  unfold Van
  omega

include hs in
lemma dim_exact (D : ℕ) (m : Fin K → ℕ) (hd : 2 * ∑ j,m j ≤ D) :
    (D+1)*(D+2) = Module.finrank F (Van hx D m) * 2 + ∑ i,m i*(m i+1) := by
  have h := (jet hx D m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (jet_surj hx hs m hd),finrank_top,Module.finrank_pi_fintype,dim] at h
  simp only [Module.finrank_fintype_fun_eq_card] at h
  rw [← twice (D+1),← h]
  simp_rw [← twice,← Finset.sum_mul]
  unfold Van
  omega
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {D L n K : ℕ} {x : Fin K → Fin 3 → F}
  (hx : ∀ i, x i ≠ 0) (hs : ConicModel.Separate x)
  {Q R : Plane F} (hq : Q.IsHomogeneous D) (hr : R.IsHomogeneous L)
  (hn : Q ≠ 0) (hn' : R ≠ 0)

def profile (x : Fin K → Fin 3 → F) (P : Plane F) := fun i => mvPolyMult P (x i)

def multVan (a b : Fin K → ℕ) (Q : Plane F) (hq : Q.IsHomogeneous D)
    (hn : Q ≠ 0) (he : D+n=L) (ha : ∀ i, a i ≤ mvPolyMult Q (x i)) :
    Van hx n b →ₗ[F] Van hx L (a+b) :=
  (((times Q hq he).comp (LinearMap.ker (jet hx n b)).subtype).codRestrict _ (by
    intro P
    by_cases hp : P.val.val = 0
    · have hz : P = 0 := Subtype.ext (Subtype.ext hp)
      rw [hz,map_zero];exact Submodule.zero_mem _
    have hb := (jet_zero hx b _ hp).mp P.property
    apply (jet_zero hx _ _ (mul_ne_zero hn hp)).mpr
    intro i
    change a i + b i ≤ mvPolyMult (Q*P.val.val) _
    rw [mvPolyMult_mul hn hp]
    exact Nat.add_le_add (ha i) (hb i)))

def pair (a b : Fin K → ℕ) (Q R : Plane F) (hq : Q.IsHomogeneous D) (hr : R.IsHomogeneous L)
    (hn : Q ≠ 0) (hn' : R ≠ 0)
    (ha : ∀ i, a i ≤ mvPolyMult Q (x i)) (hb : ∀ i, b i ≤ mvPolyMult R (x i)) (n : ℕ) :
    Van hx (L+n) b × Van hx (D+n) a →ₗ[F] Van hx (D+(L+n)) (a+b) := by
  let u := multVan hx a b Q hq hn (rfl : D+(L+n)=D+(L+n)) ha
  let v := multVan hx b a R hr hn' (show L+(D+n)=D+(L+n) by omega) hb
  refine u.coprod ?_
  exact (LinearMap.codRestrict (LinearMap.ker (jet hx (D+(L+n)) (a+b)))
    ((LinearMap.ker (jet hx (D+(L+n)) (b+a))).subtype.comp v)
    (fun P => by rw [add_comm a b];exact (v P).property))

set_option synthInstance.maxSize 8192
include hq hr hn hn' in
lemma rank_bound (hp : Prime Q) (hd : ¬ Q ∣ R) (n : ℕ) :
    Module.finrank F (Van hx (L+n) (profile x R)) + Module.finrank F (Van hx (D+n) (profile x Q)) ≤
    Module.finrank F (Van hx (D+(L+n)) (profile x Q + profile x R)) + Module.finrank F (H F n) := by
  let a := profile x Q
  let b := profile x R
  let u := pair hx a b Q R hq hr hn hn' (fun _ => le_rfl) (fun _ => le_rfl) n
  letI : AddCommGroup (Van hx (L+n) b) := Submodule.addCommGroup _
  letI : AddCommGroup (Van hx (D+n) a) := Submodule.addCommGroup _
  letI : AddCommGroup (Van hx (D+(L+n)) (a+b)) := Submodule.addCommGroup _
  let v : LinearMap.ker u →ₗ[F] H F (D+n) :=
    ((LinearMap.ker (jet hx (D+n) a)).subtype.comp (LinearMap.snd F (Van hx (L+n) b)
      (Van hx (D+n) a))).comp (LinearMap.ker u).subtype
  have he (P : LinearMap.ker u) : Q*P.val.1.val.val + R*P.val.2.val.val = 0 := by
    exact congrArg (fun y => y.val.val) (LinearMap.mem_ker.mp P.property)
  have hi : Function.Injective v := by
    intro P P' h
    have hz : P.val.2.val.val = P'.val.2.val.val := congrArg Subtype.val h
    have h1 := he P
    rw [hz] at h1
    have hh := mul_left_cancel₀ hn (add_right_cancel (h1.trans (he P').symm))
    exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext hh)) (Subtype.ext (Subtype.ext hz)))
  have hsub : LinearMap.range v ≤ LinearMap.range (times Q hq (rfl : D+n = D+n)) := by
    rintro _ ⟨P,rfl⟩
    have hv : Q ∣ R * P.val.2.val.val := by
      rw [eq_neg_of_add_eq_zero_right (he P)]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨C,hc⟩ := (hp.dvd_or_dvd hv).resolve_left hd
    have hhom : (Q*C).IsHomogeneous (D+n) := hc ▸ (show P.val.2.val.val.IsHomogeneous (D+n) from
      P.val.2.val.property)
    have he' := quotient_form Q C hq (show D ≤ D+n by omega) hhom
    rw [Nat.add_sub_cancel_left] at he'
    exact ⟨⟨homogeneousComponent n C,homogeneousComponent_isHomogeneous _ _⟩,Subtype.ext
      (hc.trans he').symm⟩
  have hk := (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le _)
  rw [LinearMap.finrank_range_of_inj hi] at hk
  have hrk := LinearMap.finrank_range_add_finrank_ker (K:=F)
    (V:=Van hx (L+n) b × Van hx (D+n) a) (V₂:=Van hx (D+(L+n)) (a+b)) u
  rw [Module.finrank_prod] at hrk
  rw [← hrk]
  exact Nat.add_le_add (Submodule.finrank_le _) hk

include hx hs hq hr hn hn' in
theorem bezout (hp : Prime Q) (hd : ¬ Q ∣ R) :
    ∑ i, mvPolyMult Q (x i) * mvPolyMult R (x i) ≤ D * L := by
  let a := profile x Q
  let b := profile x R
  let n := 2 * ∑ i,(a+b) i
  have h := rank_bound hx hq hr hn hn' hp hd n
  have hl := dim_lower hx (L+n) b
  have hr' := dim_lower hx (D+n) a
  have hu := dim_exact hx hs (D+(L+n)) (a+b) (by change n ≤ _;omega)
  have ht : Module.finrank F (H F n) * 2 = (n+1)*(n+2) := by rw [dim,twice]
  have hc : (∑ i, (a+b) i * ((a+b) i+1)) = (∑ i,a i*(a i+1)) +
      (∑ i,b i*(b i+1)) + 2 * ∑ i,a i*b i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply];ring
  rw [hc] at hu
  change (∑ i,a i*b i) ≤ D*L
  change Module.finrank F (Van hx (L+n) b) + Module.finrank F (Van hx (D+n) a) ≤
    Module.finrank F (Van hx (D+(L+n)) (a+b)) + Module.finrank F (H F n) at h
  linarith only [h,hl,hr',hu,ht]

include hx hs hq in
theorem curve (hp : Irreducible Q) (hD : 0 < D) : Curve x Q (profile x Q) D :=
  ⟨hD,hp.ne_zero,hq,fun _ => rfl,fun _ _ hn' hr hd => bezout hx hs hq hr hp.ne_zero hn' hp.prime hd⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds ConicModel
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {D : ℕ} {P : Plane F}

lemma at_origin (hn : P ≠ 0) : P.IsHomogeneous P.totalDegree ↔
    P.totalDegree ≤ mvPolyMult P 0 := by
  rw [le_mvPolyMult_iff hn,show shiftPoly P 0 = P by simp [shiftPoly,aeval_X_left_apply]]
  constructor
  · intro h m hm
    have ht := h (mem_support_iff.mp hm)
    rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl,← Finsupp.degree_eq_weight_one] at ht
    exact ht.ge
  intro h m hm
  rw [show (1 : Fin 3 → ℕ) = fun _ => 1 from rfl,← Finsupp.degree_eq_weight_one]
  exact le_antisymm (le_totalDegree (mem_support_iff.mpr hm)) (h _ (mem_support_iff.mpr hm))

lemma pos_degree (hn : P ≠ 0) (hu : ¬ IsUnit P) : 0 < P.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hp : P.coeff 0 ≠ 0 := fun h => hn (by rw [he,h,map_zero])
  exact hu (he.symm ▸ (isUnit_iff_ne_zero.mpr hp).map C)

lemma cubic_factor (hn : P ≠ 0) (hh : P.IsHomogeneous 3) (hr : ¬ Irreducible P) :
    ∃ A B : Plane F, A ≠ 0 ∧ B ≠ 0 ∧ A.IsHomogeneous 1 ∧ B.IsHomogeneous 2 ∧ P = A * B := by
  have ht := hh.totalDegree hn
  have hu : ¬ IsUnit P := by
    intro h
    obtain ⟨R,hr⟩ := h.exists_right_inv
    have hn' : R ≠ 0 := by intro hz;simp [hz] at hr
    have hdeg := totalDegree_mul_eq hn hn'
    rw [hr,totalDegree_one,ht] at hdeg;omega
  have hex : ∃ A B, P = A*B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
    by_contra! h
    exact hr ⟨hu,fun A B he => or_iff_not_imp_left.mpr (h A B he)⟩
  obtain ⟨A,B,rfl,ha,hb⟩ := hex
  have hA : A ≠ 0 := fun hz => hn (by rw [hz,zero_mul])
  have hB : B ≠ 0 := fun hz => hn (by rw [hz,mul_zero])
  have ha' := pos_degree hA ha
  have hb' := pos_degree hB hb
  have hm := (at_origin hn).mp (ht.symm ▸ hh)
  rw [totalDegree_mul_eq hA hB] at ht hm
  rw [mvPolyMult_mul hA hB] at hm
  have h0 := mvPolyMult_le_totalDegree (p:=0) hA
  have h1 := mvPolyMult_le_totalDegree (p:=0) hB
  have hha := (at_origin hA).mpr (by omega)
  have hhb := (at_origin hB).mpr (by omega)
  rcases (show A.totalDegree = 1 ∧ B.totalDegree = 2 ∨ A.totalDegree = 2 ∧ B.totalDegree = 1 by omega)
    with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨A,B,hA,hB,a ▸ hha,b ▸ hhb,rfl⟩
  · exact ⟨B,A,hB,hA,b ▸ hhb,a ▸ hha,mul_comm _ _⟩

variable [Fintype F] [DecidableEq F] {x : Fin 7 → Fin 3 → F}
  (hx : ∀ i, x i ≠ 0) (hs : Separate x) (ha : Arc x)

def incidence (x : Fin 7 → Fin 3 → F) (T : Matrix (Fin 3) (Fin 3) F) (i : Fin 7) : ℕ :=
  if eval (x i) (linSubst T Q) = 0 then 1 else 0

include hx hs ha in
lemma small_factor (hn : P ≠ 0) (hh : P.IsHomogeneous D) (hd : D ≤ 2)
    (hc : 14*D < 5 * ∑ i, mvPolyMult P (x i)) :
    D = 2 ∧ ∃ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 ∧
      ∀ i, mvPolyMult P (x i) = incidence x T i := by
  by_contra h
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq (show 5 ≤ (Finset.univ : Finset (Fin 7)).card by simp)
  let w (j i : Fin 7) : ℕ := if i+j ∈ S then 1 else 0
  have hcard (j : Fin 7) : (Finset.univ.filter fun i => i+j ∈ S).card = 5 := by
    have he := Fintype.sum_equiv (Equiv.addRight j) (w j)
      (fun i => if i ∈ S then (1:ℕ) else 0) (fun _ => rfl)
    simpa [w,← Finset.sum_filter,hS] using he
  have hc' (i : Fin 7) : ∑ j, w j i = 5 := by
    simpa [w,← Finset.sum_filter,add_comm] using hcard i
  have hb (j : Fin 7) : ∑ i,w j i * mvPolyMult P (x i) ≤ 2 * D := by
    obtain ⟨T,ht,hT⟩ := through_five ha _ (hcard j)
    have ht' := split_image hx hs ht (incidence x T) (by
      intro i;unfold incidence;split <;> simp_all only [true_and,false_and,true_or,false_or,
        not_false_eq_true,ne_eq] <;> tauto)
    have hnd : ¬ linSubst T Q ∣ P := by
      intro hp
      obtain ⟨hD,hm⟩ := short_component ht' hn hh hd hp
      exact h ⟨hD,T,ht,hm⟩
    refine le_trans (Finset.sum_le_sum ?_) (ht'.bezout P D hn hh hnd)
    intro i _
    apply Nat.mul_le_mul_right
    unfold w incidence
    split
    · rename_i hi;rw [if_pos (hT i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))]
    · omega
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hb j)
  rw [Finset.sum_comm] at ht
  simp_rw [← Finset.sum_mul,hc',← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at ht
  omega
end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
open MvPolynomial MovingLines ArcBounds ConicModel VLSAInstance
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {K : ℕ} {x : Fin K → Fin 3 → F}
  (hx : ∀ i, x i ≠ 0) (hs : Separate x)

include hx in
lemma interpolate (D : ℕ) (m : Fin K → ℕ) (hm : ∑ i,m i*(m i+1) < (D+1)*(D+2)) :
    ∃ P : Plane F, P ≠ 0 ∧ P.IsHomogeneous D ∧ ∀ i, m i ≤ mvPolyMult P (x i) := by
  have hh := dim_lower hx D m
  have hpos : 0 < Module.finrank F (Van hx D m) := by omega
  haveI := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨P,hP⟩ := exists_ne (0 : Van hx D m)
  have hn : P.val.val ≠ 0 := fun h => hP (Subtype.ext (Subtype.ext h))
  exact ⟨_,hn,P.val.property,(jet_zero hx m _ hn).mp P.property⟩

include hx hs in
lemma pair_bound {P : Plane F} (hp : P.IsHomogeneous 3) (hi : Irreducible P)
    {i j : Fin K} (hij : i ≠ j) : mvPolyMult P (x i) + mvPolyMult P (x j) ≤ 3 := by
  let m (k : Fin K) : ℕ := if k = i then 1 else if k = j then 1 else 0
  have he (k : Fin K) : m k * (m k + 1) =
      (if k=i then 2 else 0) + (if k=j then 2 else 0) := by
    unfold m;split_ifs <;> simp_all
  obtain ⟨A,ha,hh,hm⟩ := interpolate hx 1 m (by simp [he,Finset.sum_add_distrib])
  have hd : ¬ P ∣ A := by
    rintro ⟨B,rfl⟩
    have hB : B ≠ 0 := fun h => ha (by rw [h,mul_zero])
    have ht := hh.totalDegree ha
    rw [totalDegree_mul_eq hi.ne_zero hB,hp.totalDegree hi.ne_zero] at ht;omega
  have hb := bezout hx hs hp hh hi.ne_zero ha hi.prime hd
  have ht : ∑ k ∈ ({i,j} : Finset (Fin K)),mvPolyMult P (x k)*m k ≤ 3 :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      (le_trans (Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (hm k))) hb)
  simpa [m,hij,hij.symm] using ht

variable [Fintype F] [DecidableEq F] {y : Fin 7 → Fin 3 → F}
  (hy : ∀ i,y i ≠ 0) (hy' : Separate y) (ha : Arc y)

def admissible (y : Fin 7 → Fin 3 → F) (k : Fin 7) : Prop :=
  ∀ T : Matrix (Fin 3) (Fin 3) F, T.det ≠ 0 → incidence y T k = 1 →
    ∑ i, incidence y T i ≤ 5

lemma free_admits (hf : ConicFree y) (k : Fin 7) : admissible y k := by
  intro T ht _
  simpa [incidence,← Finset.sum_filter] using hf T ht

include hy hy' in
lemma mixed_admits {P : Plane F} {k : Fin 7} (hp : Curve y P (omitted k) 2) :
    admissible y k := by
  intro T ht hk
  have hh := split_image hy hy' ht (incidence y T) (fun i => by
    unfold incidence;split <;> simp_all)
  have hd : ¬ P ∣ linSubst T Q := by
    intro h
    obtain ⟨_,he⟩ := short_component hp hh.ne hh.hom le_rfl h
    have hz := (hh.profile k).symm.trans (he k)
    simp [hk,omitted] at hz
  have hb := hp.bezout _ _ hh.ne hh.hom hd
  have he (i) : incidence y T i = omitted k i * mvPolyMult (linSubst T Q) (y i) +
      (if i = k then 1 else 0) := by
    rw [hh.profile];by_cases h : i = k <;> simp [omitted,h,hk]
  simp_rw [he,Finset.sum_add_distrib]
  simpa using Nat.add_le_add_right hb 1

include hy hy' ha in
lemma seven_curve {k : Fin 7} (had : admissible y k) {P : Plane F} (hn : P ≠ 0)
    (hp : P.IsHomogeneous 3) (hm : ∀ i, (if i=k then 2 else 1) ≤ mvPolyMult P (y i)) :
    Irreducible P ∧ Curve y P (fun i => if i=k then 2 else 1) 3 := by
  have hi : Irreducible P := by
    by_contra hr
    obtain ⟨A,B,hA,hB,ha',hb',rfl⟩ := cubic_factor hn hp hr
    simp_rw [mvPolyMult_mul hA hB] at hm
    have hu : ∑ i, mvPolyMult A (y i) ≤ 2 := by
      by_contra! h
      have := (small_factor hy hy' ha hA ha' (by decide) (by omega)).1
      omega
    have hw := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hm i
    rw [Finset.sum_add_distrib] at hw
    rw [show ∑ i : Fin 7, (if i=k then 2 else 1 : ℕ) = 8 by clear * - k; revert k;decide] at hw
    obtain ⟨_,T,ht,he⟩ := small_factor hy hy' ha hB hb' (by decide) (by omega)
    have hk : incidence y T k = 1 := by
      have hz := (mvPolyMult_le_totalDegree (p:=y k) hA).trans_eq (ha'.totalDegree hA)
      have h := hm k
      rw [if_pos rfl,he] at h
      unfold incidence at h ⊢
      by_cases hz' : eval (y k) (linSubst T Q) = 0
      · exact if_pos hz'
      rw [if_neg hz'] at h;omega
    have hf := had T ht hk
    simp_rw [he] at hw;omega
  have he (i : Fin 7) : mvPolyMult P (y i) = if i=k then 2 else 1 := by
    by_cases h : i = k
    · subst i
      obtain ⟨j,hj⟩ := exists_ne k
      have hb := pair_bound hy hy' hp hi hj
      have ht := hm j
      have hu := hm k
      simp [hj] at ht hu ⊢;omega
    have hb := pair_bound hy hy' hp hi h
    have ht := hm i
    have hu := hm k
    simp [h] at ht hu ⊢;omega
  exact ⟨hi,by simpa [show profile y P = fun i => if i=k then 2 else 1 from funext he]
    using curve hy hy' hp hi (by decide)⟩

include hy hy' ha in
theorem seven_exists {k : Fin 7} (had : admissible y k) :
    ∃ P : Plane F, Irreducible P ∧ Curve y P (fun i => if i=k then 2 else 1) 3 := by
  obtain ⟨P,hn,hp,hm⟩ := interpolate hy 3 (fun i => if i=k then 2 else 1) (by exact (by decide : ∀ k : Fin 7, ∑ i : Fin 7, (if i=k then 2 else 1 : ℕ)*((if i=k then 2 else 1 : ℕ)+1) < 4*5) k)
  exact ⟨P,seven_curve hy hy' ha had hn hp hm⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Jets
