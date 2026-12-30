module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Torus
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus

open Finset
variable {K : Type*} [Field K] [DecidableEq K] {m N q : ℕ}

omit [DecidableEq K] in
theorem root_div {g : K} {a b n : ℕ} (h : IsPrimitiveRoot g n) (ha : 0 < a) (he : a*b=n) :
    IsPrimitiveRoot (g^a) b := by
  have he' := h.pow_of_dvd ha.ne' (show a ∣ n from ⟨b,he.symm⟩)
  rwa [← he,Nat.mul_div_cancel_left _ ha] at he'

theorem cosets (hN : m*N = q+1) (hm : 0 < m) {g : K} (hg : IsPrimitiveRoot g m)
    (A : Finset K) (ha : 1 ∉ A) (hn : ∀ c ∈ A, c^N = 1)
    (hr : ∀ c ∈ A, ∃ z : K, z^m=c) :
    ∃ Z : Finset K, Orbit q m N Z A := by
  have h (c : K) : ∃ z, c ∈ A → z^m = c := by
    by_cases hc : c ∈ A
    · obtain ⟨z,hz⟩ := hr c hc
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hh => (hc hh).elim⟩
  choose r hr using h
  let P := A ×ˢ range m
  let f (p : K × ℕ) := r p.1 * g^p.2
  have hv (p : K × ℕ) (hp : p ∈ P) : f p ^ m = p.1 := by
    unfold f
    rw [mul_pow,← pow_mul,mul_comm p.2 m,pow_mul,hg.pow_eq_one,one_pow,mul_one,
      hr _ (mem_product.mp hp).1]
  have he (p : K × ℕ) (hp : p ∈ P) : f p ^ (q+1) = 1 := by
    rw [← hN,pow_mul,hv p hp,hn _ (mem_product.mp hp).1]
  have hi : Set.InjOn f P := by
    rintro ⟨c,i⟩ h1 ⟨d,j⟩ h2 hh
    have hc : c = d := (hv _ h1).symm.trans ((congrArg (·^m) hh).trans (hv _ h2))
    subst d
    have hz : r c ≠ 0 := left_ne_zero_of_mul (nz (he _ h1))
    have hu := hg.pow_inj (mem_range.mp (mem_product.mp h1).2) (mem_range.mp (mem_product.mp h2).2)
      (mul_left_cancel₀ hz hh)
    exact Prod.ext rfl hu
  refine ⟨P.image f,hm,hN,?_,?_,?_,?_,g,hg⟩
  · rw [card_image_of_injOn hi,card_product,card_range,mul_comm]
  · ext c
    constructor
    · intro hc
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      rw [hv p hp]
      exact (mem_product.mp hp).1
    intro hc
    have hp : (c,0) ∈ P := mem_product.mpr ⟨hc,mem_range.mpr hm⟩
    exact mem_image.mpr ⟨_,mem_image_of_mem f hp,hv _ hp⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact he _ hp
  intro h1
  obtain ⟨p,hp,he⟩ := mem_image.mp h1
  have hc := hv p hp
  rw [he,one_pow] at hc
  exact ha (hc.symm ▸ (mem_product.mp hp).1)

theorem one_test (hq : q % 4 = 3) (hN : m*N = q+1) (hd : 4 ∣ m) (ho : Odd N)
    (a : K) : Test {a} q m N := by
  have hp : Odd m ∨ ({a} : Finset K).card % 2 = N % 2 := .inr (by
    rw [card_singleton,Nat.odd_iff.mp ho])
  obtain ⟨E,he⟩ := exponent_exists hq hd hN
    (show m = m*({a} : Finset K).card by simp) hp
  exact ⟨hp,E,he,by simp⟩

theorem two_test (hq : q % 4 = 3) (hN : Even N) {a : K}
    (ha : IsPrimitiveRoot a N) (hn : 4 ≤ N) (m : ℕ) :
    Test {a,a^2} q m N := by
  have hne : a ≠ a^2 := by
    intro he
    have hu := ha.pow_inj (by omega : 1 < N) (by omega : 2 < N) ((pow_one _).trans he)
    omega
  have hc : ({a,a^2} : Finset K).card = 2 := by simp [hne]
  have hh : a^(N/2) = -1 :=
    (root_div ha (by omega : 0 < N/2) (by rw [Nat.even_iff] at hN; omega : N/2*2=N)).eq_neg_one_of_two_right
  have h1 : (a^2)^(N/2) = 1 := by rw [← pow_mul,Nat.mul_div_cancel' hN.two_dvd,ha.pow_eq_one]
  have hk : Odd (q/2) := by rw [Nat.odd_iff]; omega
  have hu : a^((N/2:ℕ):ℤ)*lagProd {a,a^2} a^(q/2) =
      (a^2)^((N/2:ℕ):ℤ)*lagProd {a,a^2} (a^2)^(q/2) := by
    rw [zpow_natCast,zpow_natCast,hh,h1,neg_one_mul,one_mul]
    unfold lagProd
    rw [erase_insert (by simp [hne]),erase_insert_of_ne hne,erase_singleton,
      insert_empty_eq,prod_singleton,prod_singleton,← neg_sub (a^2) a,hk.neg_pow,neg_neg]
  refine ⟨.inr (by rw [hc,Nat.even_iff.mp hN]),(N/2:ℕ),?_,?_⟩
  · rw [hc]
    rw [Nat.even_iff] at hN
    push_cast
    omega
  simp only [mem_insert,mem_singleton]
  rintro c (rfl|rfl) b (rfl|rfl) <;> first | rfl | exact hu | exact hu.symm

variable (F : Type*) [Field F] [DecidableEq F] [Fintype F]

theorem proper_divisor (hq : Fintype.card F % 4 = 3) {d : ℕ} (hd : 4 ∣ d)
    (hv : d ∣ Fintype.card F + 1) (hs : d < Fintype.card F + 1) :
    ∃ T : Finset F, T.card = d ∧
      ∃ v : F → F, (∀ x ∈ T, v x ≠ 0) ∧ SelfDualGRS T (d/2) v := by
  classical
  let K := AlgebraicClosure F
  have hnz : NeZero ((Fintype.card F + 1 : ℕ) : F) := ⟨by
    rw [Nat.cast_add,Nat.cast_one,FiniteField.cast_card_eq_zero,zero_add]
    exact one_ne_zero⟩
  obtain ⟨g,hg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Fintype.card F+1)
  have h4 : 4 ∣ Fintype.card F + 1 := by omega
  obtain ⟨i,hi⟩ := show ∃ i : K, i^2 = -1 by
    obtain ⟨j,hj⟩ := h4
    have hu : IsPrimitiveRoot (g^j) 4 := root_div hg (by omega) (by omega)
    exact ⟨g^j,(root_div hu (by decide : 0 < 2) (by decide : 2*2=4)).eq_neg_one_of_two_right⟩
  have hd' : 0 < d := Nat.pos_of_dvd_of_pos hv (by omega)
  have finish (m N : ℕ) (Z A : Finset K) (h : Orbit (Fintype.card F) m N Z A)
      (hc : Z.card = d) (ht : Test A (Fintype.card F) m N) :
      ∃ T : Finset F, T.card = d ∧
        ∃ v : F → F, (∀ x ∈ T, v x ≠ 0) ∧ SelfDualGRS T (d/2) v := by
    obtain ⟨h1,h2⟩ := criterion F h hq (by omega) (by rwa [hc]) hi
    rw [hc] at h1 h2
    exact ⟨_,h1,h2.mpr ht⟩
  obtain ⟨k,hk⟩ := hv
  have hk' : 1 < k := by nlinarith
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨m,hm⟩ : ∃ m, d = 2*m := ⟨d/2,by omega⟩
    have hm' : 0 < m := by omega
    have hN : m*(2*k) = Fintype.card F+1 := by rw [hk,hm]; ring
    have ha := root_div hg hm' hN
    let a := g^m
    have hgen := root_div hg (show 0 < 2*k by omega) ((mul_comm _ _).trans hN)
    have hne : 1 ∉ ({a,a^2}:Finset K) := by
      simp only [mem_insert,mem_singleton]
      exact fun h => h.elim (fun e => ha.ne_one (by omega) e.symm)
        (fun e => ha.pow_ne_one_of_pos_of_lt (by decide : 2 ≠ 0) (by omega) e.symm)
    obtain ⟨Z,hZ⟩ := cosets hN hm' hgen {a,a^2} hne (by
      simp only [mem_insert,mem_singleton]
      rintro c (rfl|rfl)
      · exact ha.pow_eq_one
      rw [← pow_mul,mul_comm 2 (2*k),pow_mul,show a^(2*k) = 1 from ha.pow_eq_one,one_pow])
      (by
        simp only [mem_insert,mem_singleton]
        rintro c (rfl|rfl)
        · exact ⟨g,rfl⟩
        exact ⟨g^2,by rw [← pow_mul,mul_comm 2 m,pow_mul]⟩)
    apply finish m (2*k) _ _ hZ _ (two_test hq (even_two_mul _) ha (by omega) m)
    have hne' : a ≠ a^2 := fun h => (by
      have := ha.pow_inj (by omega : 1 < 2*k) (by omega : 2 < 2*k) ((pow_one _).trans h)
      omega)
    rw [hZ.size,card_pair hne',hm,mul_comm]
  have ha := root_div hg hd' hk.symm
  have hgen := root_div hg (show 0 < k by omega) ((mul_comm _ _).trans hk.symm)
  obtain ⟨Z,hZ⟩ := cosets hk.symm hd' hgen {g^d} (by simp [(ha.ne_one hk').symm])
    (by simpa using ha.pow_eq_one) (by simp)
  exact finish d k _ _ hZ (by rw [hZ.size,card_singleton,mul_one])
    (one_test hq hk.symm hd ho _)

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus
