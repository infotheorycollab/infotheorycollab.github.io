module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Fibers
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.DegreeLT

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Quadratic
open Polynomial Module
open RatFunc hiding X C
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {g : ℕ}

def equation (b c : K) : K[X] := X^2 + C b * X - C c

lemma degree_two (b c : K) : (equation b c).natDegree = 2 := by
  have h : (C b * X).natDegree < (X^2 : K[X]).natDegree := by
    refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
    simp
  rw [equation,natDegree_sub_eq_left_of_natDegree_lt,
    natDegree_add_eq_left_of_natDegree_lt h,natDegree_X_pow]
  rw [natDegree_add_eq_left_of_natDegree_lt h]
  simp

lemma no_root {b c : RatFunc F} (hb : b = 0 ∨ b = 1)
    (hc : c.intDegree = 2*(g:ℤ)+1) (y : RatFunc F) :
    ¬ (equation b c).IsRoot y := by
  intro hy
  simp [equation,IsRoot.def] at hy
  have hn : c ≠ 0 := by intro h; rw [h,intDegree_zero] at hc; omega
  have hn' : y ≠ 0 := by intro h; simp [h,hn] at hy
  have hs : (y^2).intDegree = 2*y.intDegree := by
    rw [sq,intDegree_mul hn' hn',two_mul]
  rcases hb with rfl|rfl
  · have he : y^2 = c := by simpa [sub_eq_zero] using hy
    rw [he] at hs
    omega
  have he : y^2 + y = c := by simpa [sub_eq_zero] using hy
  have ha := intDegree_add_le (show y^2+y ≠ 0 by rwa [he])
  rw [he] at ha
  have hr : c + -y = y^2 := by rw [← he]; ring
  have hd := intDegree_add_le (show c + -y ≠ 0 by rw [hr]; exact pow_ne_zero _ hn')
  rw [hr,intDegree_neg] at hd
  omega

lemma irreducible {p : F[X]} (hp : p.natDegree = 2*g+1)
    {b : RatFunc F} (hb : b = 0 ∨ b = 1) :
    Irreducible (equation b (algebraMap F[X] (RatFunc F) p)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree_two]; decide
  exact no_root (g := g) hb (by rw [intDegree_polynomial,hp]; push_cast; rfl)

open AdjoinRoot
variable (b c : K)

def other : AdjoinRoot (equation b c) :=
  -algebraMap K _ b - root (equation b c)

lemma other_root :
    (equation b c).eval₂ (algebraMap K (AdjoinRoot (equation b c))) (other b c) = 0 := by
  have h := eval₂_root (equation b c)
  rw [← AdjoinRoot.algebraMap_eq] at h
  unfold equation at h
  unfold other equation
  rw [eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C,eval₂_X,eval₂_C] at h ⊢
  linear_combination h

def swap : AdjoinRoot (equation b c) →ₐ[K] AdjoinRoot (equation b c) :=
  liftAlgHom _ (Algebra.ofId _ _) _ (other_root b c)

lemma involution : Function.Involutive (swap b c) := by
  have hh : (swap b c).comp (swap b c) = AlgHom.id K _ := by
    apply AdjoinRoot.algHom_ext
    have he : swap b c (root (equation b c)) = other b c := liftAlgHom_root ..
    rw [AlgHom.comp_apply,he,other,map_sub,map_neg,AlgHom.commutes,he,AlgHom.id_apply,other]
    abel
  exact fun a => DFunLike.congr_fun hh a

variable [Algebra F K]

def low (i : F[X] →ₐ[F] K) (g : ℕ) :=
  (degreeLT F (g-1)).map i.toLinearMap

lemma low_rank (i : F[X] →ₐ[F] K) (hi : Function.Injective i) :
    finrank F (low i g) = g-1 := by
  rw [low,← (Submodule.equivMapOfInjective i.toLinearMap hi _).finrank_eq,
      (degreeLTEquiv F (g-1)).finrank_eq,Module.finrank_pi,Fintype.card_fin]

lemma low_fixed (i : F[X] →ₐ[F] K) (σ : K →ₐ[F] K)
    (fix : ∀ a, σ (i a) = i a) {f : K} (hf : f ∈ low i g) : σ f = f := by
  obtain ⟨a,_,rfl⟩ := hf
  exact fix a

/-- Affine chart with a single distinguished point above infinity. -/
abbrev Model (b : K) (f : K → K) :=
  Option {p : K × K // p.2^2 + b*p.2 = f p.1}

namespace Model
variable {b : K} {f : K → K}

def flip : Model b f → Model b f
  | none => none
  | some p => some ⟨(p.val.1,-b-p.val.2),by
      change (-b-p.val.2)^2+b*(-b-p.val.2)=f p.val.1
      rw [← p.property]
      ring⟩

lemma flip_twice : Function.Involutive (flip (b := b) (f := f)) := by
  rintro (_|p)
  · rfl
  simp [flip]

variable (σ : K →+* K) (hb : σ b = b) (hf : ∀ a, σ (f a) = f (σ a))

def frob (hb : σ b = b) (hf : ∀ a, σ (f a) = f (σ a)) : Model b f → Model b f
  | none => none
  | some p => some ⟨(σ p.val.1,σ p.val.2), by
      have h := congrArg σ p.property
      simpa [hb,hf] using h⟩

lemma commute (a : Model b f) : frob σ hb hf (flip a) = flip (frob σ hb hf a) := by
  cases a <;> simp [frob,flip,hb]

lemma injection : Function.Injective (frob σ hb hf) := by
  rintro (_|p) (_|q) h <;> simp [frob] at h ⊢
  exact Subtype.ext (Prod.ext (σ.injective h.1) (σ.injective h.2))

end Model

open Families
variable [Fintype F]

lemma twist {p : F[X]} (ho : ringChar F ≠ 2) :
    ∃ u : F, u ≠ 0 ∧ Families.charSum (C u * p) = -Families.charSum p := by
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' ho
  refine ⟨u,u.ne_zero,?_⟩
  unfold Families.charSum chi
  simp_rw [Polynomial.eval_mul,Polynomial.eval_C,map_mul,hu]
  simp

theorem positive_odd (ho : ringChar F ≠ 2) (hg : 2 ≤ g) (hr : 6*(g:ℝ)^2 < Fintype.card F)
    (weil : ∀ v : F[X], v.Monic → Squarefree v → Odd v.natDegree → v.natDegree ≤ 2*g-1 →
      |Families.charSum v| ≤ ((v.natDegree:ℝ)-1)*√(Fintype.card F:ℝ))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ p : F[X], Squarefree p ∧ p.natDegree = 2*g+1 ∧
      Irreducible (equation 0 (algebraMap F[X] (RatFunc F) p)) ∧
      √(Fintype.card F:ℝ)/2 ≤ σ*((Fintype.card F:ℝ)+1-
        Fibers.points (· ^ 2) (fun x => p.eval x)) := by
  obtain ⟨p,_,hd,hs,a,ha,hl⟩ := odd_trace ho hg hr weil hσ
  obtain ⟨u,hu,ht⟩ := twist (p := p) ho
  rcases ha with rfl|rfl
  · have hd' : (C u * p).natDegree = 2*g+1 := by rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hu) p,hd]
    refine ⟨C u * p,?_,hd',irreducible hd' (.inl rfl),?_⟩
    · exact (Associated.squarefree_iff (associated_unit_mul_left p _ ((isUnit_iff_ne_zero.mpr hu).map C))).mpr hs
    rw [Fibers.odd ho,ht]
    simpa using hl
  refine ⟨p,hs,hd,irreducible hd (.inl rfl),?_⟩
  rw [Fibers.odd ho]
  simpa using hl

theorem positive_even [CharP F 2] [Algebra (ZMod 2) F]
    (hg : 2 ≤ g) (hr : 6*(g:ℝ)^2 < Fintype.card F)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ u v : F,
      Irreducible (equation 1 (algebraMap F[X] (RatFunc F) (X^(2*g+1)+C u*X+C v))) ∧
      √(Fintype.card F:ℝ)/2 ≤ σ*((Fintype.card F:ℝ)+1-
        Fibers.points Fibers.AS (fun x => x^(2*g+1)+u*x+v)) := by
  obtain ⟨u,v,h⟩ := even_trace hg hr hσ
  refine ⟨u,v,irreducible (g := g) ?_ (.inr rfl),?_⟩
  · have h1 : (C u*X).natDegree < (X^(2*g+1) : F[X]).natDegree := by
      refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
      simp
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt,
      natDegree_add_eq_left_of_natDegree_lt h1,natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt h1]
    simp
  rw [Fibers.even]
  simpa using h

namespace Model
variable {b : K} {f : K → K}

lemma card [Fintype K] :
    (Fintype.card (Model b f) : ℝ) = Fibers.points (fun y => y^2+b*y) f := by
  simp only [Model,Fintype.card_option,Fintype.card_subtype,Fibers.points,Nat.cast_add,
    Nat.cast_one]

variable {J V : Type*} [AddCommGroup J] [Field V] [Algebra K V]

/-- Remaining geometric inputs. The base field K here is the geometric
constant field, not the finite field of evaluation. -/
structure Geometry (b : K) (f : K → K) (J V : Type*) [AddCommGroup J] [Field V]
    [Algebra K V] (g : ℕ) where
  fr : K →+* K
  fb : fr b = b
  ff : ∀ a, fr (f a) = f (fr a)
  j : Model b f → J
  origin : j none = 0
  phi : J →+ J
  frobenius : ∀ x, j (frob fr fb ff x) = phi (j x)
  conjugate : ∀ x, j (flip x) = -j x
  lang : Function.Surjective (fun a => a - phi a)
  coord : K[X] →ₐ[K] V
  inj : Function.Injective coord
  deck : V →ₐ[K] V
  base : ∀ a, deck (coord a) = coord a
  ord : V → Model b f → ℤ
  covariant : ∀ h, h ≠ 0 → ∀ x, ord h (flip x) = ord (deck h) x
  rr : Model b f → Submodule K V
  finiteRR : ∀ q, FiniteDimensional K (rr q)
  poles : ∀ q, ∀ p ∈ degreeLT K (g-1), coord p ∈ rr q
  dimension : ∀ q, q ≠ none → finrank K (rr q) ≤ g-1
  principal : ∀ (q : Model b f) (E : Multiset (Model b f)),
    E.card = 2*g-2 → (E.map j).sum = j q →
    ∃ h ∈ rr q, h ≠ 0 ∧ ∀ x, x ≠ none →
      (@Multiset.count (Model b f) (fun a b => Classical.propDecidable (a = b)) x E : ℤ) = (@ite ℤ (x=q) (Classical.propDecidable _) 1 0) + ord h x

def Geometry.toHyperelliptic (D : Geometry b f J V g) :
    Hyperelliptic (Model b f) J K V g where
  j := D.j
  infinity := none
  atInfinity := D.origin
  inv := flip
  fixes := rfl
  involution := flip_twice
  tau := flip ∘ frob D.fr D.fb D.ff
  injective := flip_twice.injective.comp (injection D.fr D.fb D.ff)
  commute x := by simp only [Function.comp_apply,commute]
  phi := D.phi
  twisted x := by rw [Function.comp_apply,D.conjugate,D.frobenius]
  lang := D.lang
  valuation := D.ord
  low := low D.coord g
  rr := D.rr
  finiteRR := D.finiteRR
  inclusion q := by
    rintro _ ⟨a,ha,rfl⟩
    exact D.poles q a ha
  polynomials := (low_rank D.coord D.inj).ge
  riemannRoch := D.dimension
  invariant h hh hn x := by rw [D.covariant h hn,low_fixed D.coord D.deck D.base hh]
  principal := D.principal
end Model
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths.Quadratic
