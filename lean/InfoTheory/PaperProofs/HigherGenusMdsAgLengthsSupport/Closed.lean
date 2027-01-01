module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Local
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Sections

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
open Finset Module
open scoped Classical
noncomputable section
variable {F K W P J L : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Fintype P] [AddCommGroup J] [Fintype J] {g : ℕ}

/-- P enumerates places of degree at most 2g. An enumeration up to g-1
alone need not include the support of an effective canonical residual.
J coordinates are relative to a degree-one divisor, not a rational point. -/
structure Closed (C : Places F K W) (P J : Type*) [Fintype P] [AddCommGroup J] (g : ℕ) where
  place : P ↪ W
  pos : ∀ p, 0 < C.deg (place p)
  cls : P → J
  canonical : J
  ell : ℕ → J → ℕ
  rr : ∀ a ≤ 2*g-2, ∀ b,
    ell a b + g = a + 1 + ell (2*g-2-a) (canonical-b)
  effective : ∀ a ≤ 2*g-2, ∀ b, 0 < ell a b ↔ ∃ l : List P,
    (l.map (C.deg ∘ place)).sum = a ∧ (l.map cls).sum = b
  points : ∀ d, 1 ≤ d → d ≤ g-1 →
    (d:ℝ) * (univ.filter fun u => C.deg (place u) = d).card ≤
      (Fintype.card F:ℝ)^d + 1 + 2*g*(Real.sqrt (Fintype.card F:ℝ))^d

namespace Closed
variable {C : Places F K W} (X : Closed C P J g)

def deg (l : List P) := (l.map (C.deg ∘ X.place)).sum
def cl (l : List P) := (l.map X.cls).sum
def poles (l : List P) (w : W) := (l.map X.place).count w

omit [Fintype J] in
lemma budget (l : List P) (t : Finset W) :
    ∑ v ∈ t, X.poles l v * C.deg v ≤ X.deg l := by
  induction l with
  | nil => simp [poles,deg]
  | cons u l ih =>
    have he (v : W) : X.poles (u::l) v * C.deg v =
        X.poles l v * C.deg v + if X.place u = v then C.deg v else 0 := by
      simp [poles,List.count_cons,add_mul]
    simp_rw [he]
    rw [sum_add_distrib,sum_ite_eq]
    change _ ≤ C.deg (X.place u) + X.deg l
    split <;> omega

omit [Fintype J] in
lemma small (d : ℕ) (hd : 1 ≤ d) (ht : d ≤ g-1) :
    (univ.filter fun u => C.deg (X.place u) = d).card ≤ (2*g+2)*Fintype.card F^d := by
  let q : ℝ := Fintype.card F
  let n := (univ.filter fun u => C.deg (X.place u) = d).card
  have hq : 1 ≤ q := by unfold q; exact_mod_cast Fintype.card_pos
  have h1 : 1 ≤ q^d := one_le_pow₀ hq
  have h2 : (Real.sqrt q)^d ≤ q^d :=
    pow_le_pow_left₀ (Real.sqrt_nonneg q) (Real.sqrt_le_self_iff.mpr (.inr hq)) d
  have h := X.points d hd ht
  have hn : (n:ℝ) ≤ (d:ℝ)*n := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)
  suffices (n:ℝ) ≤ (2*(g:ℝ)+2)*q^d by unfold q at this; exact_mod_cast this
  calc
    _ ≤ _ := hn.trans h
    _ ≤ _ := by
      change q^d+1+2*g*(Real.sqrt q)^d ≤ _
      linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*(g:ℝ))]

omit [Fintype J] in
lemma inactive (δ : J) (hδ : δ ≠ 0) : ¬ 0 < X.ell 0 δ := by
  intro h
  obtain ⟨l,hd,hc⟩ := (X.effective 0 (Nat.zero_le _) δ).mp h
  cases l with
  | nil => exact hδ (by simpa using hc.symm)
  | cons p l =>
    change C.deg (X.place p) + X.deg l = 0 at hd
    have := X.pos p
    omega

def paths (δ : J) (hδ : δ ≠ 0) : Paths P J g (Fintype.card F) where
  degree := C.deg ∘ X.place
  pos := X.pos
  places := X.small
  live l := 0 < X.ell (X.deg l) (X.cl l+δ)
  start := by simpa [cl,deg] using X.inactive δ hδ
  cls := X.cl

def theta : Finset J := univ.filter fun a => 0 < X.ell (g-1) a

lemma cover (δ : J) (hδ : δ ≠ 0) :
    X.theta.filter (fun a => a+δ ∈ X.theta) ⊆ (X.paths δ hδ).ends [] (g-1) := by
  intro a ha
  obtain ⟨h,h'⟩ := mem_filter.mp ha
  obtain ⟨l,hd,hc⟩ := (X.effective (g-1) (by omega) a).mp (mem_filter.mp h).2
  refine mem_filter.mpr ⟨mem_univ _,l,hd,?_,?_⟩
  · rw [List.append_nil]
    change 0 < X.ell (X.deg l) (X.cl l+δ)
    rw [show X.deg l = _ from hd,show X.cl l = _ from hc]
    exact (mem_filter.mp h').2
  rw [List.append_nil]
  exact hc

/-- The ordinary Riemann–Roch space of an effective divisor and the
kernel of evaluation outside it realize the corresponding class dimensions.
Over all short degrees L may be an algebraic closure of F. -/
structure Realization (L : Type*) [Field L] [Algebra F L] where
  finite : ∀ l, FiniteDimensional F ((C.poles (X.poles l)).space 1)
  dimension : ∀ l, X.deg l ≤ 2*g-2 →
    finrank F ((C.poles (X.poles l)).space 1) = X.ell (X.deg l) (X.cl l)
  residue : ∀ u, C.regular (X.place u) →ₐ[F] L
  vanishes : ∀ u a, residue u a = 0 → 0 < C.ord (X.place u) a
  kernel : ∀ l u, X.deg l ≤ 2*g-2 → C.deg (X.place u) ≤ X.deg l →
    ∀ h : X.poles l (X.place u) = 0,
    finrank F (LinearMap.ker (Places.ev (residue u) h)) =
      X.ell (X.deg l-C.deg (X.place u)) (X.cl l-X.cls u)

theorem chart (R : X.Realization L) {δ : J} (hδ : δ ≠ 0)
    (l : List P) (d : ℕ) (hd : 1 ≤ d) (ht : (X.paths δ hδ).weight l + d ≤ g-1)
    (hl : ¬ (X.paths δ hδ).live l) :
    ∃ H, Nonempty (Places.Chart C H (X.paths δ hδ) l d L) := by
  change X.deg l + d ≤ g-1 at ht
  change ¬ 0 < X.ell (X.deg l) (X.cl l + δ) at hl
  have rr := X.rr (X.deg l) (by omega) (X.cl l + δ)
  obtain ⟨s,hs,hc⟩ := (X.effective (2*g-2-X.deg l) (by omega)
    (X.canonical-(X.cl l+δ))).mp (by omega)
  change X.deg s = _ at hs
  change X.cl s = _ at hc
  refine ⟨X.poles s,⟨{
    place := X.place
    degree := fun _ => rfl
    finite := R.finite s
    rr := ?_
    budget := fun t => (X.budget s t).trans (by omega)
    residue := fun u _ _ => R.residue u
    vanish := fun u _ _ => R.vanishes u
    jump := ?_ }⟩⟩
  · change _ + X.deg l = _
    rw [R.dimension s (by omega),hs,hc]
    omega
  intro u hu hm he
  have hw : C.deg (X.place u) = d := (mem_filter.mp hm).2
  have ha := (mem_filter.mp hu).2
  change 0 < X.ell (C.deg (X.place u)+X.deg l) (X.cls u + X.cl l + δ) at ha
  rw [hw] at ha
  have hb := X.rr (d+X.deg l) (by omega) (X.cls u + X.cl l + δ)
  rw [R.kernel s u (by omega) (by omega) he,hw,hs,hc,
    show 2*g-2-X.deg l-d = 2*g-2-(d+X.deg l) by omega,
    show X.canonical-(X.cl l+δ)-X.cls u = X.canonical-(X.cls u+X.cl l+δ) by abel]
  change g ≤ _ + X.deg l + d
  omega

lemma intersection (R : X.Realization L) (hg : 2 ≤ g) (δ : J) (hδ : δ ≠ 0) :
    (X.theta.filter fun a => a+δ ∈ X.theta).card ≤ Paths.growth g ^ (g-1) * Fintype.card F^(g-2) := by
  apply theta_intersection K L hg (X.paths δ hδ) _ _ (X.cover δ hδ)
  intro l d hd ht hl
  obtain ⟨H,⟨A⟩⟩ := X.chart R hδ l d hd ht hl
  exact ⟨A.toStep⟩

/-- The genus-two exceptional case uses uniqueness of a divisor in a
zero-dimensional complete linear system. The degree-zero class test
follows from the empty list, without a rational base point. -/
lemma two (Y : Closed C P J 2)
    (unique : ∀ u v : List P, Y.deg u = 2 → Y.deg v = 2 → Y.cl u = Y.cl v →
      Y.ell 2 (Y.cl u) = 1 → u.Perm v)
    (δ : J) (hδ : δ ≠ 0) :
    (Y.theta.filter fun a => a+δ ∈ Y.theta).card ≤ 2 := by
  have atom (a : J) (ha : a ∈ Y.theta) : ∃ p, C.deg (Y.place p) = 1 ∧ Y.cls p = a := by
    obtain ⟨l,hl,hc⟩ := (Y.effective 1 (by decide) a).mp (mem_filter.mp ha).2
    cases l with
    | nil => simp at hl
    | cons p l =>
      cases l with
      | nil => exact ⟨p,by simpa using hl,by simpa using hc⟩
      | cons q l =>
        change C.deg (Y.place p)+(C.deg (Y.place q)+Y.deg l) = 1 at hl
        have := Y.pos p
        have := Y.pos q
        omega
  apply genus_two_intersection _ Y.canonical _ _ hδ
  intro a ha b hb c hc d hd he hac had
  obtain ⟨u,hu,rfl⟩ := atom a ha
  obtain ⟨v,hv,rfl⟩ := atom b hb
  obtain ⟨w,hw,rfl⟩ := atom c hc
  obtain ⟨z,hz,rfl⟩ := atom d hd
  by_contra hn
  have h0 := Y.inactive (Y.canonical - (Y.cls u + Y.cls v)) (sub_ne_zero.mpr (Ne.symm hn))
  have rr := Y.rr 2 (by decide) (Y.cls u + Y.cls v)
  norm_num at rr
  have hp := unique [u,v] [w,z] (by simp [deg,hu,hv]) (by simp [deg,hw,hz])
    (by simpa [cl] using he) (by simp [cl]; omega)
  have hm : u ∈ [w,z] := hp.mem_iff.mp (by simp)
  rcases List.mem_cons.mp hm with h|h
  · exact hac (congrArg Y.cls h)
  exact had (congrArg Y.cls (List.mem_singleton.mp h))

open Sampling Real
variable {R D V : Type*} [Fintype R] [Nonempty R] [AddCommGroup D]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {r h : ℕ} {t c : ℝ}

/-- The selected subspace is the evaluation image in coordinates on
L(G). In particular there is no assumption that the selected code is
already MDS, or that a suitable translate of theta has been found. -/
theorem fixed (B : X.Realization L) (x : R ↪ J) (Z : ZetaData g t)
    (hg : 2 ≤ g) (ht : 4*(g:ℝ) ≤ t) (ht' : densityCost g ≤ t) (hq : t^2 = Fintype.card F)
    (hJ : Z.classes = Fintype.card J) (hT : X.theta.card ≤ (univ.image Z.effective).card)
    (hk : g+2 ≤ h+1) (hp : 0 < c) (hr : 2*exp 1 ≤ (r:ℝ))
    (drl : DLR h r c) (hsize : Sampling.threshold h (sparsity g) ≤ Fintype.card F)
    (hx : Fintype.card F ≤ 2*Fintype.card R)
    (hq' : exp 1 ≤ (Fintype.card F:ℝ))
    (hl : costBound h (sparsity g) r c * ((h+g+3:ℕ):ℝ)^h ≤ Fintype.card F)
    (A : Divisors J D W K) (hθ : A.theta g = (X.theta : Set J))
    (T : ∀ n, (Fin n ↪ R) → h+g+3 ≤ n → A.Atlas F V Set.univ n g (h+1))
    (hx' : ∀ n y hn i, (T n y hn).x i = x (y i)) :
    ∃ (n : ℕ) (y : Fin n ↪ R) (hn : h+g+3 ≤ n) (b : J),
      (Fintype.card F:ℝ)*log (Fintype.card F) ≤ costBound h (sparsity g) r c * (n:ℝ)^h ∧
      MeetsSingleton (LinearMap.range ((T n y hn).ev b)) (h+1) := by
  have s := sparse_of_zeta (theta := X.theta) Z hg ht ht' hq hJ hT (X.intersection B hg)
  obtain ⟨n,y,b,hn,hfree⟩ := free_sequence x s (by omega : 3 ≤ h)
    (by unfold sparsity; omega) hp hr drl hsize hx
  have hq0 : 0 < (Fintype.card F:ℝ) := (exp_pos _).trans_le hq'
  have hr' : 1 ≤ r := Nat.succ_le_of_lt (by
    exact_mod_cast (show 0 < (r:ℝ) by linarith [exp_pos 1]))
  have hh : h+g+3 ≤ n := by
    by_contra! hlt
    have hm := pow_lt_pow_left₀ (show (n:ℝ) < ((h+g+3:ℕ):ℝ) by exact_mod_cast hlt)
      (by positivity) (show h ≠ 0 by omega)
    have h1 := mul_lt_mul_of_pos_left hm (cost_pos h (sparsity g) hr' c)
    have h2 := le_mul_of_one_le_right hq0.le ((Real.le_log_iff_exp_le hq0).mpr hq')
    exact (not_lt.mpr (hl.trans (h2.trans hn))) h1
  refine ⟨n,y,hh,b,hn,?_⟩
  apply ((T n y hh).toSpaces.singleton_iff (by omega) (by omega) (Set.mem_univ b)).mpr
  intro S hS
  rw [hθ]
  simp_rw [hx']
  exact hfree S hS
end Closed
end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
