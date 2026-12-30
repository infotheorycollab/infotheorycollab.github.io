module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Quadrilateral
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Hyperplanes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Exact codimension-two pair projections
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

/-!
## Attainment of the codimension-two corner

Subtract the sum over normals annihilating the union flat from the sum
over those annihilating the larger object. This gives a dual proof of
the precise mixture, including the degenerate case of a full union.
-/

theorem coordinate_plane_cost (hm : r+2 = m) {I : Object r m} {A : Cube m}
    (ha : A ⊆ I.valᶜ) {w : Cube m → ℝ} {p : Object r m → ℝ}
    (hp : Dual (monomial r m) w p) :
    p I + (∑ x ∈ I.val.powerset, w x) ≤ ∑ x ∈ plane univ A, w x := by
  have hs : I.val.powerset ⊆ plane univ A := by
    intro x hx
    have he : A ∩ x = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun j hj hj' =>
      mem_compl.mp (ha hj) (mem_powerset.mp hx hj'))
    simp [plane,dot_eq,he]
  have hrec : Recover (monomial r m) I (plane univ A \ I.val.powerset) := by
    apply (coset I (by omega)).mpr
    have he : (fun x => bits (plane univ A \ I.val.powerset) x + bits I.val.powerset x) =
        bits (plane univ A) := by
      funext x
      by_cases hx : x ∈ I.val.powerset
      · simp [bits,hx,hs hx]
      simp [bits,hx]
    rw [he,show m-r-1 = m-(univ : Cube m).card+1 by rw [card_univ,Fintype.card_fin]; omega]
    exact plane_degree _ _
  have h := hp _ _ hrec
  rwa [sum_sdiff_eq_sub hs,le_sub_iff_add_le] at h

theorem codim_budget (hm : r+2 = m) (I J : Object r m) (hK : 2 ≤ (I.val \ J.val).card)
    {w : Cube m → ℝ} {p : Object r m → ℝ} (hp : Dual (monomial r m) w p) :
    let K := (2:ℝ)^(I.val \ J.val).card
    let D := (2:ℝ)^(I.val ∪ J.val)ᶜ.card
    4*(D-1)*p I + (3*K-4)*D*p J ≤ (K*D-2) * ∑ x,w x := by
  let U := I.val ∪ J.val
  let K := (2:ℝ)^(I.val \ J.val).card
  let D := (2:ℝ)^Uᶜ.card
  let T := ∑ x,w x
  let B := ∑ x ∈ J.val.powerset,w x
  let C := ∑ x ∈ U.powerset,w x
  let F (A) := ∑ x ∈ plane univ A,w x
  let X := Uᶜ.powerset
  let Y := J.valᶜ.powerset
  have hs : X ⊆ Y := flat_sub (compl_le_compl (show J.val ⊆ U from subset_union_right))
  have hk : 2^J.valᶜ.card = K*D := by
    unfold K D
    rw [← pow_add]
    congr 1
    have hu : U.card = (I.val \ J.val).card + J.val.card := by
      have he : U = (I.val \ J.val) ∪ J.val := by ext; simp [U]
      rw [he,card_union_of_disjoint sdiff_disjoint]
    have hu' := card_le_univ U
    rw [Fintype.card_fin] at hu'
    rw [card_compl,card_compl,Fintype.card_fin]
    omega
  have hav (Q : Cube m) : 2 * (∑ A ∈ Qᶜ.powerset,F A) =
      2^Qᶜ.card * (T + ∑ x ∈ Q.powerset,w x) := by
    have hh := plane_average (subset_univ Q) w
    rwa [show (univ \ Q) = Qᶜ by ext; simp,
      show (univ : Cube m).powerset = univ by ext; simp] at hh
  have ha : 2 * (∑ A ∈ X,F A) = D*(T+C) := hav U
  have hb : 2 * (∑ A ∈ Y,F A) = K*D*(T+B) := by rw [← hk]; exact hav J.val
  have hx : (X.card : ℝ) = D := by simp [X,D]
  have hy : (Y.card : ℝ) = K*D := by rw [← hk]; simp [Y]
  have h₁ : 4*(D-1)*p I ≤ D*(T+C)-2*T := by
    have hh (A) (hA : A ∈ X.erase ∅) : 2*p I ≤ F A := by
      have hsub : A ⊆ I.valᶜ := (mem_powerset.mp (mem_erase.mp hA).2).trans
        (compl_le_compl (show I.val ⊆ U from subset_union_left))
      have hp' := coordinate_plane_cost hm hsub hp
      unfold F
      linarith [hp _ _ (standard_recovery I)]
    have hh' := sum_le_sum hh
    have h0 : ∅ ∈ X := by simp [X]
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem h0,Nat.cast_sub (card_pos.mpr ⟨_,h0⟩),
      hx,Nat.cast_one,sum_erase_eq_sub h0] at hh'
    have ht : F ∅ = T := by
      have he : plane (univ : Cube m) ∅ = univ := by ext; simp [plane,dot_eq]
      unfold F
      rw [he]
    linarith
  have h₂ : (3*K-4)*D*p J ≤ (K-1)*D*T-D*C := by
    have hh (A) (hA : A ∈ Y \ X) : p J+B ≤ F A :=
      coordinate_plane_cost hm (mem_powerset.mp (mem_sdiff.mp hA).1) hp
    have hh' := sum_le_sum hh
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
      hx,hy,sum_sdiff_eq_sub hs] at hh'
    have hge : 2 ≤ K := by
      unfold K
      exact (show (2:ℝ) = 2^1 by norm_num).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hp' : p J ≤ B := hp _ _ (standard_recovery J)
    have he := mul_le_mul_of_nonneg_left hp'
      (mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ D by unfold D; positivity))
    linarith
  change 4*(D-1)*p I + (3*K-4)*D*p J ≤ (K*D-2)*T
  linarith

/-!
## A single dual for all codimension-two pairs with at least two missing bits

Use the same prices when the union fills the cube. Test the odd half of
each hyperplane against two-sided inequalities: the upper side tests
the complementary even half.
-/

structure TwoPrices (s t u d N P δ a b z : ℝ) : Prop where
  Ps : P = N/2-s
  ratio : (3*s-4*d)*δ = s*(t-s)
  pos : 0 ≤ δ
  upper : 2*δ ≤ t
  center : 0 ≤ P - 2*δ
  first : (s-d)*a = 2*δ
  second : (t-d)*b = δ
  cross : (u-s-t+d)*z = u-s-δ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hz : 1 ≤ z
  hz' : z ≤ 4/3
  sa : 2*δ ≤ s*a
  sa' : s*a ≤ 8/3*δ
  tb : t*b ≤ 2*δ
  singleA : s*a + (u-s)*z = u + 4*δ
  singleB : t*b + (u-t)*z = u

theorem two_prices {s t u d N : ℝ} (hd : 0 < d) (hs : 4*d ≤ s) (ht : 2*s ≤ t)
    (hu : s*t = u*d) (hn : u ≤ N) :
    ∃ P δ a b z, TwoPrices s t u d N P δ a b z := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hsd : 0 < s-d := by linarith
  have htd : 0 < t-d := by linarith
  have hu' : 4*t ≤ u := by apply le_of_mul_le_mul_right _ hd; nlinarith
  have hU : 0 < u-s-t+d := by linarith
  have h : 0 < 3*s-4*d := by linarith
  let P := N/2-s
  let δ := s*(t-s)/(3*s-4*d)
  let a := 2*δ/(s-d)
  let b := δ/(t-d)
  let z := (u-s-δ)/(u-s-t+d)
  have he : (3*s-4*d)*δ = s*(t-s) := mul_div_cancel₀ _ h.ne'
  have hp : 0 ≤ δ := div_nonneg (mul_nonneg hs'.le (by linarith)) h.le
  have hδ : 2*δ ≤ t := by
    apply le_of_mul_le_mul_left _ h
    nlinarith [mul_nonneg ht'.le (show 0 ≤ s-4*d by linarith)]
  have ha : 0 ≤ a := div_nonneg (by linarith) hsd.le
  have hb : 0 ≤ b := div_nonneg hp htd.le
  have he₁ : (s-d)*a = 2*δ := mul_div_cancel₀ _ hsd.ne'
  have he₂ : (t-d)*b = δ := mul_div_cancel₀ _ htd.ne'
  have he₃ : (u-s-t+d)*z = u-s-δ := mul_div_cancel₀ _ hU.ne'
  have hz : 1 ≤ z := by apply le_of_mul_le_mul_left _ hU; linarith
  have hu₁ : 4*t+s-4*d ≤ u := by
    apply le_of_mul_le_mul_right _ hd
    nlinarith [mul_nonneg (show 0 ≤ t-d by linarith) (show 0 ≤ s-4*d by linarith)]
  have hz' : z ≤ 4/3 := by apply le_of_mul_le_mul_left _ hU; linarith
  refine ⟨P,δ,a,b,z,rfl,he,hp,hδ,by unfold P; linarith,he₁,he₂,he₃,ha,hb,hz,hz',
    by nlinarith,by nlinarith [mul_le_mul_of_nonneg_right hs ha],
    by nlinarith [mul_nonneg (show 0 ≤ t-2*d by linarith) hb],?_,?_⟩
  · apply mul_left_cancel₀ hsd.ne'
    have h₁ : s*((s-d)*a) = s*(2*δ) := by rw [he₁]
    have h₂ : s*((u-s-t+d)*z) = s*(u-s-δ) := by rw [he₃]
    have h₃ : s*t*z = u*d*z := by rw [hu]
    linarith
  · apply mul_left_cancel₀ htd.ne'
    have h₁ : t*((t-d)*b) = t*δ := by rw [he₂]
    have h₂ : t*((u-s-t+d)*z) = t*(u-s-δ) := by rw [he₃]
    have h₃ : s*t*z = u*d*z := by rw [hu]
    linarith

theorem two_charge {s t u d N P δ a b z : ℝ} (hd : 0 < d) (hs : 4*d ≤ s)
    (ht : 2*s ≤ t) (hu : 4*t ≤ u) (hn : u ≤ N)
    (hp : TwoPrices s t u d N P δ a b z)
    {i j k l n : ℝ}
    (h : (i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 ∧ n = 0) ∨
      (n = N ∧ ((i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨
        (i = 0 ∧ j = s ∧ k = 0 ∧ l = u) ∨ (i = 0 ∧ j = 0 ∧ k = t ∧ l = u) ∨
        (i = 0 ∧ j = s ∧ k = t ∧ l = u) ∨ (i = d ∧ j = s ∧ k = t ∧ l = u)))) :
    let X := (j-i)*a
    let Y := (k-i)*b
    let Z := X+Y+(l-j-k+i)*z+(n-l)
    2*X ≤ Z ∧ 2*Y ≤ Z ∧ Z ≤ N+2*X ∧ Z ≤ N+4*δ+2*Y := by
  have h₀ := hp.pos
  have h₁ := hp.upper
  have h₂ := hp.sa
  have h₃ := hp.sa'
  have h₄ := hp.tb
  have h₅ := hp.singleA
  have h₆ := hp.singleB
  have h₇ := mul_nonneg (show 0 ≤ t by linarith) hp.hb
  have h₈ := mul_le_mul_of_nonneg_left hp.hz (show 0 ≤ t by linarith)
  have h₉ := mul_le_mul_of_nonneg_left hp.hz' (show 0 ≤ t by linarith)
  have h₁₀ := hp.first
  have h₁₁ := hp.second
  have h₁₂ := hp.cross
  dsimp only
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,h⟩
  · refine ⟨?_,?_,?_,?_⟩ <;> linarith
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  all_goals refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem affine_word {c : Cube m → ZMod 2} (hc : Degree 1 c) :
    ∃ A, ∀ x, c x = c ∅ + dot A x := by
  let A := univ.filter fun j => anf c {j} ≠ 0
  refine ⟨A,fun x => ?_⟩
  let f := fun j : Fin m => ({j} : Cube m)
  let T := x.image f
  have h : insert ∅ T ⊆ x.powerset := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · simp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    simpa [f] using hj
  have hs : ∑ t ∈ insert ∅ T, anf c t = c x := by
    rw [← anf_involution c x]
    refine sum_subset h fun t ht hn => hc t ?_
    by_contra! he
    obtain h0|h1 : t.card = 0 ∨ t.card = 1 := by omega
    · exact hn (mem_insert.mpr (.inl (card_eq_zero.mp h0)))
    obtain ⟨j,rfl⟩ := card_eq_one.mp h1
    exact hn (mem_insert.mpr (.inr (mem_image.mpr
      ⟨j,mem_powerset.mp ht (mem_singleton_self _),rfl⟩)))
  have hj : ∅ ∉ T := by simp [T,f]
  have hi : Function.Injective f := by intro j k h; simpa [f] using h
  rw [sum_insert hj] at hs
  unfold T at hs
  rw [sum_image hi.injOn] at hs
  rw [← hs,dot_comm]
  refine congrArg₂ (· + ·) (by simp [anf]) ?_
  apply sum_congr rfl
  intro j _
  by_cases hh : anf c {j} = 0
  · simp [mono,A,f,hh]
  · have h1 : anf c {j} = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hh
    simp [mono,A,f,h1]

noncomputable def traceMass (A I : Cube m) : ℝ :=
  if (A ∩ I).Nonempty then 2^I.card else 0

noncomputable def oddPrice (A x : Cube m) : ℝ :=
  if dot A x = 0 then 0 else 1

theorem trace_sum (A I : Cube m) : 2 * (∑ x ∈ I.powerset, oddPrice A x) = traceMass A I := by
  have he (x) : oddPrice A x = 1 - (if dot A x = 0 then 1 else 0) := by
    unfold oddPrice
    split <;> norm_num
  by_cases h : (A ∩ I).Nonempty
  · simp_rw [he]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter]
    have ht : ((plane I A).card : ℝ)*2 = 2^I.card := by exact_mod_cast plane_half h
    unfold plane at ht
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,traceMass,ite_eq_left h]
    rw [sum_const,nsmul_eq_mul,mul_one]
    linarith
  · have heq : A ∩ I = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [traceMass,ite_eq_right h]
    have hz : ∑ x ∈ I.powerset, oddPrice A x = 0 := by
      apply sum_eq_zero
      intro x hx
      have he : A ∩ x = ∅ := eq_empty_of_forall_notMem fun j hj => by
        have hh := mem_inter.mpr ⟨(mem_inter.mp hj).1,mem_powerset.mp hx (mem_inter.mp hj).2⟩
        rw [heq] at hh
        contradiction
      simp [oddPrice,dot_eq,he]
    rw [hz,mul_zero]

noncomputable def codPrice (I J : Cube m) (w a b z : ℝ) (x : Cube m) :=
    (if x = ∅ then w else 0) + a*(mark I.powerset x - mark (I ∩ J).powerset x)
      + b*(mark J.powerset x - mark (I ∩ J).powerset x)
      + z*(mark (I ∪ J).powerset x - mark I.powerset x - mark J.powerset x +
          mark (I ∩ J).powerset x) + (1 - mark (I ∪ J).powerset x)

theorem mark_average (I : Cube m) (f : Cube m → ℝ) :
    ∑ x, f x * mark I.powerset x = ∑ x ∈ I.powerset, f x := by
  simp_rw [mark,mul_ite,mul_zero,mul_one]
  rw [← sum_filter,show univ.filter (fun x => x ∈ I.powerset) = I.powerset by ext; simp]

theorem cod_charge (I J : Cube m) (w a b z : ℝ) (f : Cube m → ℝ) :
    let T := fun K : Cube m => ∑ x ∈ K.powerset, f x
    ∑ x, f x * codPrice I J w a b z x =
      f ∅ * w + (T I-T (I ∩ J))*a + (T J-T (I ∩ J))*b +
        (T (I ∪ J)-T I-T J+T (I ∩ J))*z + ((∑ x,f x)-T (I ∪ J)) := by
  simp only [codPrice,mul_add,mul_sub,mul_ite,mul_zero,mul_one]
  simp only [mul_left_comm (f _) a,mul_left_comm (f _) b,mul_left_comm (f _) z]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,mark_average,sum_ite_eq',mem_univ,↓reduceIte]
  ring

theorem cod_inside (I J : Cube m) (w a b z : ℝ) (f : Cube m → ℝ) :
    ∑ x ∈ I.powerset, f x * codPrice I J w a b z x =
      f ∅ * w + ((∑ x ∈ I.powerset,f x) - ∑ x ∈ (I ∩ J).powerset, f x)*a := by
  have hh (x) (hx : x ∈ I.powerset) :
      f x * codPrice I J w a b z x =
        (if x = ∅ then f x*w else 0) +
        (f x - if x ∈ (I ∩ J).powerset then f x else 0)*a := by
    have hi := mem_powerset.mp hx
    have hu : x ⊆ I ∪ J := hi.trans subset_union_left
    by_cases hj : x ⊆ J <;> by_cases hz : x = ∅ <;>
      simp [codPrice,mark,hi,hj,hu,hz,subset_inter_iff]
  rw [sum_congr rfl hh,sum_add_distrib,sum_ite_eq',ite_eq_left (by simp),← sum_mul,
    sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (flat_sub inter_subset_left)]

theorem cod_swap (I J : Cube m) (w a b z : ℝ) :
    codPrice I J w a b z = codPrice J I w b a z := by
  funext x
  unfold codPrice
  rw [inter_comm,union_comm]
  ring

theorem two_trace {I J : Cube m} {P δ a b z : ℝ}
    (hs : 4*(2:ℝ)^(I ∩ J).card ≤ 2^I.card) (ht : 2*(2:ℝ)^I.card ≤ 2^J.card)
    (hu : 4*(2:ℝ)^J.card ≤ 2^(I ∪ J).card)
    (hp : TwoPrices (2^I.card) (2^J.card) (2^(I ∪ J).card) (2^(I ∩ J).card) (2^m) P δ a b z)
    (A : Cube m) :
    let w := codPrice I J (P-2*δ) a b z
    let G := fun K : Cube m => ∑ x ∈ K.powerset, oddPrice A x * w x
    let T := ∑ x, oddPrice A x * w x
    2*G I ≤ T ∧ 2*G J ≤ T ∧ 2*T ≤ 2^m+4*G I ∧ 2*T ≤ 2^m+4*δ+4*G J := by
  have hn : (2:ℝ)^(I ∪ J).card ≤ 2^m :=
    pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ (I ∪ J))
  have hh := two_charge (i := traceMass A (I ∩ J)) (j := traceMass A I)
    (k := traceMass A J) (l := traceMass A (I ∪ J)) (n := traceMass A univ)
    (by positivity) hs ht hu hn hp
  have hcs : (A ∩ (I ∩ J)).Nonempty → (A ∩ I).Nonempty ∧ (A ∩ J).Nonempty := by
    rintro ⟨j,hj⟩
    simp only [mem_inter] at hj
    exact ⟨⟨j,mem_inter.mpr ⟨hj.1,hj.2.1⟩⟩,⟨j,mem_inter.mpr ⟨hj.1,hj.2.2⟩⟩⟩
  have hu' : (A ∩ (I ∪ J)).Nonempty ↔ (A ∩ I).Nonempty ∨ (A ∩ J).Nonempty := by
    simp only [Finset.Nonempty,mem_inter,mem_union]; grind
  specialize hh (by
    by_cases ha : A.Nonempty
    · right
      constructor
      · simp [traceMass,ha]
      by_cases hc : (A ∩ (I ∩ J)).Nonempty
      · simp [traceMass,hc,(hcs hc).1,(hcs hc).2,hu']
      by_cases hi : (A ∩ I).Nonempty <;> by_cases hj : (A ∩ J).Nonempty <;>
        simp [traceMass,hc,hi,hj,hu']
    · left
      simp [traceMass,not_nonempty_iff_eq_empty.mp ha])
  have hz : oddPrice A ∅ = 0 := by simp [oddPrice,dot_eq]
  have he : traceMass A univ = 2 * ∑ x, oddPrice A x := by
    rw [← trace_sum,show (univ : Cube m).powerset = univ by ext; simp]
  dsimp only at hh ⊢
  rw [he] at hh
  simp only [← trace_sum] at hh
  have hj := cod_inside J I (P-2*δ) b a z (oddPrice A)
  rw [cod_swap,inter_comm J I,hz] at hj
  rw [cod_inside,hj,cod_charge,hz]
  dsimp only
  obtain ⟨ha,hb,hc,hd⟩ := hh
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem plane_charge (hm : r+2 = m) {I : Object r m} (w : Cube m → ℝ) {p : ℝ}
    (hs : ∑ x ∈ I.val.powerset, w x = p)
    (hh : ∀ A, let T := ∑ x, oddPrice A x * w x
               let V := ∑ x ∈ I.val.powerset, oddPrice A x * w x
               2*V ≤ T ∧ T-2*V ≤ (∑ x,w x)-2*p)
    {R : Finset (Cube m)} (hr : Recover (monomial r m) I R) : p ≤ ∑ x ∈ R, w x := by
  have hdeg := (coset I (by omega)).mp hr
  rw [show m-r-1 = 1 by omega] at hdeg
  obtain ⟨A,ha⟩ := affine_word hdeg
  let f := fun x => bits R x + bits I.val.powerset x
  let d := fun x => if f x = 0 then (0:ℝ) else 1
  have eq (x) : (if x ∈ R then w x else 0) =
      (if x ∈ I.val.powerset then w x else 0) + d x*w x -
      2*(if x ∈ I.val.powerset then d x*w x else 0) := by
    by_cases hx : x ∈ R <;> by_cases hi : x ∈ I.val.powerset <;>
      simp only [d,f,bits,hx,hi,ite_true,ite_false,CharTwo.add_self_eq_zero] <;> norm_num; ring
  have hsum := sum_congr (s₁ := univ) rfl (fun x _ => eq x)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,← sum_filter,
    show univ.filter (fun x => x ∈ R) = R by ext; simp,
    show univ.filter (fun x => x ∈ I.val.powerset) = I.val.powerset by ext; simp,hs] at hsum
  have hb := hh A
  dsimp only at hb
  by_cases h₀ : f ∅ = 0
  · have he (x) : d x = oddPrice A x := by
      unfold d oddPrice
      rw [show f x = f ∅ + dot A x from ha x,h₀,zero_add]
    simp_rw [he] at hsum
    linarith [hb.1]
  · have he (x) : d x = 1 - oddPrice A x := by
      have h₁ : f ∅ = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ h₀
      unfold d oddPrice
      rw [show f x = f ∅ + dot A x from ha x,h₁]
      by_cases h : dot A x = 0
      · simp [h]
      have h' := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ h
      simp [h',CharTwo.add_self_eq_zero]
    simp_rw [he,sub_mul,one_mul,sum_sub_distrib,hs] at hsum
    linarith [hb.2]

theorem cod_facet (hm : r+2 = m) {I J : Object r m}
    (hl : I.val.card < J.val.card) (hk : 2 ≤ (I.val \ J.val).card)
    {x y : ℝ} (hxy : PairProjection I J x y) :
    let s := (2:ℝ)^I.val.card
    let t := (2:ℝ)^J.val.card
    let d := (2:ℝ)^(I.val ∩ J.val).card
    let N := (2:ℝ)^m
    let P := N/2-s
    let δ := s*(t-s)/(3*s-4*d)
    P*x + (P-δ)*y ≤ N+P-s := by
  let s := (2:ℝ)^I.val.card
  let t := (2:ℝ)^J.val.card
  let u := (2:ℝ)^(I.val ∪ J.val).card
  let d := (2:ℝ)^(I.val ∩ J.val).card
  let N := (2:ℝ)^m
  have hd : 0 < d := by unfold d; positivity
  have hs : 4*d ≤ s := by
    have hh := card_sdiff_add_card_inter I.val J.val
    unfold d s
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : 2*s ≤ t := by
    unfold s t
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hl
  have hu : s*t = u*d := by
    unfold s t u d
    rw [← pow_add,← pow_add,card_union_add_card_inter]
  have hn : u ≤ N := pow_le_pow_right₀ (by norm_num)
    (by simpa using card_le_univ (I.val ∪ J.val))
  have hu' : 4*t ≤ u := by apply le_of_mul_le_mul_right _ hd; nlinarith
  obtain ⟨P,δ,a,b,z,h⟩ := two_prices hd hs ht hu hn
  let w := codPrice I.val J.val (P-2*δ) a b z
  have hw (x) : 0 ≤ w x := by
    have ha := h.ha
    have hb := h.hb
    have hz := h.hz
    have hc := h.center
    by_cases hx : x = ∅
    · simpa [hx,w,codPrice,mark] using hc
    by_cases hi : x ⊆ I.val
    · have huu : x ⊆ I.val ∪ J.val := hi.trans subset_union_left
      by_cases hj : x ⊆ J.val <;>
        simp [w,codPrice,mark,hx,hi,hj,huu,subset_inter_iff]; linarith
    by_cases hj : x ⊆ J.val
    · have huu : x ⊆ I.val ∪ J.val := hj.trans subset_union_right
      simp [w,codPrice,mark,hx,hi,hj,huu,subset_inter_iff]; linarith
    by_cases huu : x ⊆ I.val ∪ J.val <;>
      simp [w,codPrice,mark,hx,hi,hj,huu,subset_inter_iff]; linarith
  have htotal : ∑ x,w x = N+P-s := by
    have he := cod_charge I.val J.val (P-2*δ) a b z (fun _ => 1)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_finset,
      Fintype.card_fin,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at he
    unfold w
    rw [he]
    change P-2*δ + (s-d)*a + (t-d)*b + (u-s-t+d)*z + (N-u) = _
    rw [h.first,h.second,h.cross]
    ring
  have hI : ∑ x ∈ I.val.powerset,w x = P := by
    have he := cod_inside I.val J.val (P-2*δ) a b z (fun _ => 1)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at he
    unfold w
    rw [he]
    change P-2*δ + (s-d)*a = _
    rw [h.first]
    ring
  have hJ : ∑ x ∈ J.val.powerset,w x = P-δ := by
    have he := cod_inside J.val I.val (P-2*δ) b a z (fun _ => 1)
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat,
      inter_comm J.val I.val] at he
    unfold w
    rw [cod_swap,he]
    change P-2*δ + (t-d)*b = _
    rw [h.second]
    ring
  have hi (A) := two_trace (I := I.val) (J := J.val) hs ht hu' h A
  have hne : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have he : δ = s*(t-s)/(3*s-4*d) :=
    (eq_div_iff (by linarith)).mpr ((mul_comm _ _).trans h.ratio)
  change (N/2-s)*x + (N/2-s-s*(t-s)/(3*s-4*d))*y ≤ N+(N/2-s)-s
  rw [← he,← h.Ps,← htotal]
  apply pair_bound hne hxy w hw
  · intro R hR
    apply plane_charge hm w hI _ hR
    intro A
    obtain ⟨h₁,_,h₃,_⟩ := hi A
    refine ⟨h₁,?_⟩
    rw [htotal]
    unfold w N
    have he' := h.Ps
    unfold N at he'
    linarith
  · intro R hR
    apply plane_charge hm w hJ _ hR
    intro A
    obtain ⟨_,h₂,_,h₄⟩ := hi A
    refine ⟨h₂,?_⟩
    rw [htotal]
    unfold w N
    have he' := h.Ps
    unfold N at he'
    linarith

theorem codim_mixture (hm : r+2 = m) {I J : Object r m}
    (hl : I.val.card < J.val.card) (hk : 2 ≤ (I.val \ J.val).card) :
    let K := (2:ℝ)^(I.val \ J.val).card
    let D := (2:ℝ)^(I.val ∪ J.val)ᶜ.card
    PairProjection I J (4*(D-1)/(K*D-2)) ((3*K-4)*D/(K*D-2)) := by
  let K := (2:ℝ)^(I.val \ J.val).card
  let D := (2:ℝ)^(I.val ∪ J.val)ᶜ.card
  have hK : 4 ≤ K := (show (4:ℝ) = 2^2 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) hk)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hd : 0 < K*D-2 := by nlinarith
  have hx : 0 ≤ 4*(D-1)/(K*D-2) := div_nonneg (by linarith) hd.le
  have hy : 0 ≤ (3*K-4)*D/(K*D-2) := div_nonneg
    (mul_nonneg (by linarith) (by linarith)) hd.le
  have h : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  apply (six_orbits (by omega) I J hx hy).mpr
  refine ⟨fun he => (h he).elim,?_⟩
  intro w p _ _ hp
  rw [pair_sum_demand h,← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ hd]
  have hb := codim_budget hm I J hk hp
  dsimp only at hb
  unfold K D
  linarith

theorem codim_polytope (hm : r+2 = m) {I J : Object r m}
    (hl : I.val.card < J.val.card) (hk : 2 ≤ (I.val \ J.val).card) :
    let K := (2:ℝ)^(I.val \ J.val).card
    let D := (2:ℝ)^(I.val ∪ J.val)ᶜ.card
    pairRegion I J = quad (intercept r m I.val.card) (intercept r m J.val.card)
      (4*(D-1)/(K*D-2)) ((3*K-4)*D/(K*D-2)) := by
  let K := (2:ℝ)^(I.val \ J.val).card
  let D := (2:ℝ)^(I.val ∪ J.val)ᶜ.card
  let s := (2:ℝ)^I.val.card
  let t := (2:ℝ)^J.val.card
  let d := (2:ℝ)^(I.val ∩ J.val).card
  let N := (2:ℝ)^m
  let P := N/2-s
  let δ := s*(t-s)/(3*s-4*d)
  have hK : 4 ≤ K := (show (4:ℝ) = 2^2 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) hk)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hd : 0 < K*D-2 := by nlinarith
  have h : I ≠ J := fun h => hl.ne (congrArg (fun i : Object r m => i.val.card) h)
  have hr' : r < m := by omega
  apply Set.Subset.antisymm _ (pair_hull hr' h (codim_mixture hm hl hk))
  rintro ⟨x,y⟩ hp
  change PairProjection I J x y at hp
  have h₁ := cod_facet hm hl hk hp
  have h₂ := pair_sum hm.le hl hp
  have hq : (2:ℝ)^(r+1) = N/2 := by
    unfold N
    rw [← hm,pow_succ _ (r+1)]
    ring
  have hs : s = K*d := by
    unfold K d s
    rw [← pow_add,card_sdiff_add_card_inter]
  have hn : N = K*D*t := by
    unfold N K D t
    rw [← pow_add,← pow_add]
    have he : (I.val ∪ J.val).card = (I.val \ J.val).card + J.val.card := by
      have he : I.val ∪ J.val = (I.val \ J.val) ∪ J.val := by ext; simp
      rw [he,card_union_of_disjoint sdiff_disjoint]
    have hu := card_le_univ (I.val ∪ J.val)
    rw [Fintype.card_fin] at hu
    rw [card_compl,Fintype.card_fin]
    congr 1
    omega
  have hp' : 0 < P := by unfold P; rw [← hq]; exact pow_step I.property
  have ha : P*intercept r m I.val.card = N+P-s := by
    unfold intercept
    rw [hq,show N/2 - 2^I.val.card = P from rfl,mul_add,mul_div_cancel₀ _ hp'.ne']
    unfold s
    ring
  have hb : intercept r m J.val.card = (3*K*D-4)/(K*D-2) := by
    unfold intercept
    rw [hq,← show N = (2:ℝ)^m from rfl,hn]
    change 1 + (K*D*t-t)/(K*D*t/2-t) = _
    have ht : 0 < t := by unfold t; positivity
    have hl : 0 < K*D*t/2-t := by nlinarith [mul_pos hd ht]
    field_simp
    ring
  have hδ : δ*(3*K-4) = K*(t-s) := by
    unfold δ
    rw [hs,show 3*(K*d)-4*d = (3*K-4)*d by ring]
    have h₀ : 0 < 3*K-4 := by linarith
    have h₁ : 0 < d := by unfold d; positivity
    field_simp
    exact mul_div_cancel_right₀ _ (by linarith)
  have hcorner :
      P*(4*(D-1)/(K*D-2))+(P-δ)*((3*K-4)*D/(K*D-2)) = N+P-s := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff hd.ne']
    have h₀ : δ*(3*K-4)*D = K*(t-s)*D := by rw [hδ]
    unfold P
    linarith
  have hx : 0 ≤ 4*(D-1)/(K*D-2) := div_nonneg (by linarith) hd.le
  have hy : 0 < (3*K-4)*D/(K*D-2) := div_pos
    (mul_pos (by linarith) (by linarith)) hd
  obtain ⟨f,hf,rfl,rfl⟩ := hp
  apply inside_quad (b := P-δ) (c := 1) (intercept_pos hr' I.property)
    (intercept_pos hr' J.property) hx hy.le (add_pos_of_nonneg_of_pos hx hy)
    hp' zero_lt_one (hf.nonneg _) (hf.nonneg _)
  · rw [hcorner,ha]
  · rw [hb]; ring
  · rw [ha]; exact h₁
  · simpa using h₂

noncomputable def codCorner (m l k : ℕ) : ℝ :=
  (2^(m-max 1 k+1)-2^(l+1))/(2^(m-1)-2^l)

theorem cod_geometry (hm : r+2 = m) {I J : Object r m}
    (hl : I.val.card < J.val.card) :
    let k := (I.val \ J.val).card
    let u := (I.val ∪ J.val).card
    let x := codCorner m J.val.card k
    pairRegion I J = quad (intercept r m I.val.card) (intercept r m J.val.card)
      x (intercept r m J.val.card - x) ∧
    0 ≤ x ∧ x ≤ 2 ∧ (x = 2 ↔ k ≤ 1) ∧ (x = 0 ↔ u = m) := by
  let k := (I.val \ J.val).card
  let u := (I.val ∪ J.val).card
  let l := J.val.card
  have hle : l ≤ r := J.property
  have hu : u = k+l := by
    have he : I.val ∪ J.val = (I.val \ J.val) ∪ J.val := by ext; simp
    unfold u k l
    rw [he,card_union_of_disjoint sdiff_disjoint]
  have hu' : u ≤ m := by simpa using card_le_univ (I.val ∪ J.val)
  change pairRegion I J = quad _ _ (codCorner m l k) (intercept r m l - codCorner m l k) ∧
    0 ≤ codCorner m l k ∧ codCorner m l k ≤ 2 ∧ (codCorner m l k = 2 ↔ k ≤ 1) ∧
    (codCorner m l k = 0 ↔ u = m)
  by_cases hk : k ≤ 1
  · have he : codCorner m l k = 2 := by
      unfold codCorner
      rw [max_eq_left hk,pow_succ,pow_succ _ l]
      have hp : (0:ℝ) < 2^(m-1)-2^l := sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
      rw [div_eq_iff hp.ne']
      ring
    rw [he]
    have h₁ : (I.val ∪ J.val).card ≤ r+1 := by change u ≤ _; omega
    have h₂ : (I.val \ J.val).card ≤ m-r-1 := by change k ≤ _; omega
    exact ⟨(ysz_iff hm.le hl).mpr ⟨h₁,h₂⟩,by norm_num,le_rfl,by simp [hk],by
      have hn : u ≠ m := by omega
      simp [hn]⟩
  let K := (2:ℝ)^k
  let D := (2:ℝ)^(m-u)
  let t := (2:ℝ)^l
  have hK : 4 ≤ K := (show (4:ℝ) = 2^2 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hp : 0 < K*D-2 := by nlinarith
  have ht : 0 < t := by unfold t; positivity
  have h₁ : (2:ℝ)^(m-k+1) = D*t*2 := by
    unfold D t
    rw [← pow_add,← pow_succ,show m-u+l+1 = m-k+1 by omega]
  have h₂ : (2:ℝ)^m = K*D*t := by
    unfold K D t
    rw [← pow_add,← pow_add,show k+(m-u)+l = m by omega]
  have h₃ : (2:ℝ)^(m-1) = K*D*t/2 := by
    rw [← h₂,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),← pow_succ,show m-1+1 = m by omega]
  have hpos : 0 < K*D*t/2-t := by nlinarith [mul_pos hp ht]
  have he : codCorner m l k = 4*(D-1)/(K*D-2) := by
    unfold codCorner
    rw [max_eq_right (by omega),h₁,h₃,pow_succ _ l]
    change (D*t*2-t*2)/(K*D*t/2-t) = _
    field_simp
    ring
  have hf : intercept r m l - codCorner m l k = (3*K-4)*D/(K*D-2) := by
    rw [he,intercept,show r+1=m-1 by omega,h₂,h₃]
    change 1+(K*D*t-t)/(K*D*t/2-t)-_ = _
    field_simp
    ring
  have ht' : codCorner m l k < 2 := by
    rw [he,div_lt_iff₀ hp]
    nlinarith
  refine ⟨?_,by rw [he]; exact div_nonneg (by linarith) hp.le,ht'.le,by simp [ht'.ne,hk],?_⟩
  · rw [hf,he]
    have hf' := codim_polytope hm hl (show 2 ≤ (I.val \ J.val).card by change 2 ≤ k; omega)
    dsimp only at hf'
    rw [card_compl,Fintype.card_fin] at hf'
    exact hf'
  · rw [he,div_eq_zero_iff]
    by_cases hu'' : u = m
    · simp [D,hu'']
    · have hd : 1 < D := one_lt_pow₀ (by norm_num) (by omega)
      simp [hp.ne',hu'',show D-1 ≠ 0 by linarith]

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
