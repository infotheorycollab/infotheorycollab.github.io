module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Chart

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus

open Finset
variable {K : Type*} [Field K] [DecidableEq K] {Z A : Finset K} {m N q n t : ℕ}

/-- Twice the exponent before taking m-th powers. -/
theorem twice (hq : q % 4 = 3) (hm : 0 < m) (hn : 0 < n)
    (hd : 4 ∣ n) (hN : m*N = q+1) (ht : n = m*t) :
    2*exponent q m n + m*N = m*(2*(q/2)+t) := by
  unfold exponent
  have he : m-1+1 = m := by omega
  have h1 := congrArg (· * (q/2)) he
  have h2 : 2*((n-2)/2)+2 = n := by omega
  have h3 : 2*(q/2)+1 = q := by omega
  linarith

theorem parity (hq : q % 4 = 3) (hm : 0 < m) (hn : 0 < n)
    (hd : 4 ∣ n) (hN : m*N = q+1) (ht : n = m*t)
    (he : m ∣ exponent q m n) : Odd m ∨ t % 2 = N % 2 := by
  obtain ⟨l,hl⟩ := he
  have hh := twice hq hm hn hd hN ht
  have hu : 2*l+N = 2*(q/2)+t := by
    apply Nat.eq_of_mul_eq_mul_left hm
    linarith [congrArg (2 * ·) hl]
  right
  omega

theorem exponent_exists (hq : q % 4 = 3) (hd : 4 ∣ n)
    (hN : m*N = q+1) (ht : n = m*t) (hp : Odd m ∨ t % 2 = N % 2) :
    ∃ E : ℤ, 2*E = (N:ℤ) + (2-t)*(q/2:ℕ) := by
  have he : t % 2 = N % 2 := by
    rcases hp with hp|hp
    · have hn : Even n := by rw [Nat.even_iff]; omega
      have hn' : Even (m*N) := by rw [Nat.even_iff,hN]; omega
      rw [ht,Nat.even_mul] at hn
      rw [Nat.even_mul] at hn'
      have hu := Nat.not_even_iff_odd.mpr hp
      exact (Nat.even_iff.mp (hn.resolve_left hu)).trans (Nat.even_iff.mp (hn'.resolve_left hu)).symm
    exact hp
  have hz : (2:ℤ) ∣ (N:ℤ) + (2-t)*(q/2:ℕ) := by
    have he' : (N:ℤ) % 2 = (t:ℤ) % 2 := by omega
    have hh : ((q/2:ℕ):ℤ) % 2 = 1 := by omega
    rw [Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod,Int.sub_emod,he',hh]
    omega
  obtain ⟨E,hE⟩ := hz
  exact ⟨E,hE.symm⟩

/-- The polynomial exponent and the printed integral E differ by a
multiple of q+1. The nonnegative version avoids division inside K. -/
theorem exponent_identity (hq : q % 4 = 3) (hm : 0 < m) (hn : 0 < n)
    (hd : 4 ∣ n) (hN : m*N = q+1) (ht : n = m*t)
    {E : ℤ} (hE : 2*E = (N:ℤ) + (2-t)*(q/2:ℕ)) :
    (exponent q m n:ℤ) = (m:ℤ)*E + (q+1)*((n/4:ℕ)-1:ℤ) := by
  have hu : 2*(exponent q m n:ℤ) + m*N = (m:ℤ)*(2*(q/2:ℕ)+t) :=
    by exact_mod_cast twice hq hm hn hd hN ht
  have h1 : (m:ℤ)*N = (q:ℤ)+1 := by exact_mod_cast hN
  have h2 : (n:ℤ) = m*t := by exact_mod_cast ht
  have h3 : 2*((q/2:ℕ):ℤ)+1 = q := by omega
  have h4 : 4*((n/4:ℕ):ℤ) = n := by omega
  linarith [congrArg ((m:ℤ)*·) hE,congrArg (· * ((q/2:ℕ):ℤ)) h2,
    congrArg (· * ((q/2:ℕ):ℤ)) h4,congrArg (· * ((n/4:ℕ):ℤ)) h3]

def Flat (Z A : Finset K) (q m : ℕ) :=
  ∀ z ∈ Z, ∀ y ∈ Z,
    z ^ exponent q m Z.card * lagProd A (z^m) ^ (q/2) =
    y ^ exponent q m Z.card * lagProd A (y^m) ^ (q/2)

def Test (A : Finset K) (q m N : ℕ) :=
  (Odd m ∨ A.card % 2 = N % 2) ∧
    ∃ E : ℤ, 2*E = (N:ℤ) + (2-A.card)*(q/2:ℕ) ∧
      ∀ c ∈ A, ∀ b ∈ A, c^E * lagProd A c ^ (q/2) = b^E * lagProd A b ^ (q/2)

theorem Orbit.divides (h : Orbit q m N Z A) (hn : 0 < Z.card) (hf : Flat Z A q m) :
    m ∣ exponent q m Z.card := by
  obtain ⟨z,hz⟩ := card_pos.mp hn
  obtain ⟨g,hg⟩ := h.generator
  have he : (g*z)^m = z^m := by rw [mul_pow,hg.pow_eq_one,one_mul]
  have ht := hf (g*z) (h.fiber (he ▸ h.mem hz)) z hz
  rw [he,mul_pow,mul_assoc] at ht
  apply (hg.pow_eq_one_iff_dvd _).mp
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (nz (h.norm z hz)))
    (pow_ne_zero _ (lag_ne _ _))) (ht.trans (one_mul _).symm)

theorem Orbit.reduce (h : Orbit q m N Z A) (hq : q % 4 = 3)
    (hn : 0 < Z.card) (hd : 4 ∣ Z.card) {E : ℤ}
    (he : 2*E = (N:ℤ) + (2-A.card)*(q/2:ℕ)) {z : K} (hz : z ∈ Z) :
    z ^ exponent q m Z.card = (z^m)^E := by
  have hm := h.norm _ hz
  rw [← zpow_natCast,exponent_identity hq h.mpos hn hd h.index h.size he,zpow_add₀ (nz hm),
    zpow_mul,zpow_mul,zpow_natCast,show (q:ℤ)+1 = ((q+1:ℕ):ℤ) by omega,zpow_natCast,hm,
    one_zpow,mul_one]

theorem Orbit.test (h : Orbit q m N Z A) (hq : q % 4 = 3)
    (hn : 0 < Z.card) (hd : 4 ∣ Z.card) : Flat Z A q m ↔ Test A q m N := by
  constructor
  · intro hf
    have hp := parity hq h.mpos hn hd h.index h.size (h.divides hn hf)
    obtain ⟨E,he⟩ := exponent_exists hq hd h.index h.size hp
    refine ⟨hp,E,he,?_⟩
    intro c hc b hb
    rw [← h.full] at hc hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [← h.reduce hq hn hd he hz,← h.reduce hq hn hd he hy]
    exact hf z hz y hy
  rintro ⟨_,E,he,hu⟩ z hz y hy
  rw [h.reduce hq hn hd he hz,h.reduce hq hn hd he hy]
  exact hu _ (h.mem hz) _ (h.mem hy)

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra F K]

/-- Theorem 5(b). The labels A are the m-th powers of representatives.
The test records integrality of E explicitly and uses signed powers in K. -/
theorem criterion (h : Orbit (Fintype.card F) m N Z A)
    (hq : Fintype.card F % 4 = 3) (hn : 0 < Z.card) (hd : 4 ∣ Z.card)
    {i : K} (hi : i^2 = -1) :
    let T := Z.image (coord F i)
    T.card = Z.card ∧
    ((∃ v : F → F, (∀ x ∈ T, v x ≠ 0) ∧ SelfDualGRS T (Z.card/2) v) ↔
      Test A (Fintype.card F) m N) := by
  intro T
  have hc : T.card = Z.card := card_image_of_injOn (h.inj F hq hi)
  refine ⟨hc,?_⟩
  rw [grs_criterion (show T.card = 2*(Z.card/2) by omega),← h.test hq hn hd]
  obtain ⟨b,hb,he⟩ := h.scalar F hq (by omega) (by rw [Nat.even_iff]; omega) hi
  have hh (z) (hz : z ∈ Z) (y) (hy : y ∈ Z) :
      quadraticChar F (lagProd T (coord F i z)) = quadraticChar F (lagProd T (coord F i y)) ↔
      z ^ exponent (Fintype.card F) m Z.card * lagProd A (z^m) ^ (Fintype.card F/2) =
      y ^ exponent (Fintype.card F) m Z.card * lagProd A (y^m) ^ (Fintype.card F/2) := by
    rw [sign_eq F hq (lag_ne _ _) (lag_ne _ _),← (algebraMap F K).injective.eq_iff]
    unfold T
    rw [he z hz,he y hy,mul_right_inj' hb]
  constructor
  · exact fun ht z hz y hy => (hh z hz y hy).mp
      (ht _ (mem_image_of_mem _ hz) _ (mem_image_of_mem _ hy))
  intro hf c hc d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
  exact (hh z hz y hy).mpr (hf z hz y hy)

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Torus
