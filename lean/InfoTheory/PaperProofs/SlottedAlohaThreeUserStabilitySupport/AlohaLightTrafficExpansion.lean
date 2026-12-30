import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaLightTrafficBalance
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaLightTrafficTail
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceCovariance

/-! Quantitative second-order estimates from the exact finite inflow balance. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

private def oneOneLeading (P : Params3) : ℝ :=
  P.lam2 * P.lam3 * (P.r2 + P.r3 - P.r2 * P.r3) /
    (P.r2 * P.r3 * (P.s2 + P.s3))

/-- The four main inflow terms give the (1,1) leading term with an
explicit error in the first three total-population tails. -/
theorem aloha_light_joint_atom_estimate (P : Params3)
    {m0 m2 m3 m11 T1 T2 T3 R : ℝ}
    (hm2one : P.lam2 ≤ 1) (hm3one : P.lam3 ≤ 1)
    (hm0 : |m0 - 1| ≤ T1) (hm2 : |m2 - P.lam2/P.r2| ≤ 2*T2)
    (hm3 : |m3 - P.lam3/P.r3| ≤ 2*T2)
    (hm2₀ : 0 ≤ m2) (hm3₀ : 0 ≤ m3)
    (hm2q : m2 ≤ P.lam2 / P.r2) (hm3q : m3 ≤ P.lam3 / P.r3)
    (hm11₀ : 0 ≤ m11) (hm11q : m11 ≤ T2)
    (hR₀ : 0 ≤ R) (hR : R ≤ (P.lam2 + P.lam3)*T2 + T3)
    (hbalance : m11 =
      m0 * (P.lam2 * P.lam3) +
      m2 * ((1-P.r2)*(1-P.lam2)*P.lam3 + P.r2*P.lam2*P.lam3) +
      m3 * ((1-P.r3)*P.lam2*(1-P.lam3) + P.r3*P.lam2*P.lam3) +
      m11 * ((1-P.s2-P.s3)*(1-P.lam2)*(1-P.lam3) +
        P.s2*P.lam2*(1-P.lam3) + P.s3*(1-P.lam2)*P.lam3) + R) :
    |m11-oneOneLeading P| ≤
      (P.lam2*P.lam3*(T1+P.lam2/P.r2+P.lam3/P.r3) +
        5*(P.lam2+P.lam3)*T2+T3) / (P.s2+P.s3) := by
  let x := P.lam2
  let y := P.lam3
  let s := P.s2 + P.s3
  let H := (1-s)*(1-x)*(1-y) + P.s2*x*(1-y) + P.s3*(1-x)*y
  have hx : 0 ≤ x := P.hlam2_pos.le
  have hy : 0 ≤ y := P.hlam3_pos.le
  have hs : 0 < s := add_pos P.s2_pos P.s3_pos
  have hs1 : s ≤ 1 := P.s2_add_s3_lt_one.le
  have hr (p : ℝ) (hp : p ≤ 1) : P.q1*p ≤ 1 := by
    calc
      _ ≤ P.q1*1 := mul_le_mul_of_nonneg_left hp P.q1_pos.le
      _ ≤ 1 := by simpa using P.q1_le_one
  have hr2 : P.r2 ≤ 1 := hr P.p2 P.hp2_lt.le
  have hr3 : P.r3 ≤ 1 := hr P.p3 P.hp3_lt.le
  have hbox2 : 0 ≤ 1-P.r2 ∧ 1-P.r2 ≤ 1 :=
    ⟨sub_nonneg.mpr hr2, sub_le_self _ P.r2_pos.le⟩
  have hbox3 : 0 ≤ 1-P.r3 ∧ 1-P.r3 ≤ 1 :=
    ⟨sub_nonneg.mpr hr3, sub_le_self _ P.r3_pos.le⟩
  have hK2 : |2*P.r2-1| ≤ 1 := abs_le.mpr ⟨by linarith [P.r2_pos], by linarith⟩
  have hK3 : |2*P.r3-1| ≤ 1 := abs_le.mpr ⟨by linarith [P.r3_pos], by linarith⟩
  have hT2 : 0 ≤ T2 := hm11₀.trans hm11q
  have hH : |H-(1-s)| ≤ 2*(x+y) := by
    let A := (1-s)*(x+y-x*y)
    let B := P.s2*x*(1-y)
    let C := P.s3*(1-x)*y
    have hA : 0 ≤ A ∧ A ≤ x+y := by
      have hxy : x*y ≤ x := by
        simpa using mul_le_mul_of_nonneg_left hm3one hx
      have hN : 0 ≤ x+y-x*y := by linarith
      refine ⟨mul_nonneg (sub_nonneg.mpr hs1) hN, ?_⟩
      calc
        _ ≤ 1*(x+y-x*y) := mul_le_mul_of_nonneg_right (by linarith) hN
        _ ≤ _ := by linarith only [mul_nonneg hx hy]
    have hs2 := le_trans (le_add_of_nonneg_right P.s3_pos.le : P.s2 ≤ s) hs1
    have hs3 := le_trans (le_add_of_nonneg_left P.s2_pos.le : P.s3 ≤ s) hs1
    have hB : 0 ≤ B ∧ B ≤ x := by
      refine ⟨mul_nonneg (mul_nonneg P.s2_pos.le hx) (sub_nonneg.mpr hm3one), ?_⟩
      calc
        _ ≤ (1*x)*1 := mul_le_mul (mul_le_mul_of_nonneg_right hs2 hx)
          (sub_le_self _ hy) (sub_nonneg.mpr hm3one) (by positivity)
        _ = _ := by simp
    have hC : 0 ≤ C ∧ C ≤ y := by
      refine ⟨mul_nonneg (mul_nonneg P.s3_pos.le (sub_nonneg.mpr hm2one)) hy, ?_⟩
      calc
        _ ≤ (1*1)*y := mul_le_mul_of_nonneg_right
          (mul_le_mul hs3 (sub_le_self _ hx) (sub_nonneg.mpr hm2one) zero_le_one) hy
        _ = _ := by simp
    have he : H-(1-s) = -A+B+C := by dsimp [H,A,B,C,s,x,y]; ring
    rw [he, abs_le]
    constructor <;> linarith only [hA.1,hA.2,hB.1,hB.2,hC.1,hC.2,hx,hy]
  let E0 := (m0-1)*(x*y)
  let E2a := (m2-x/P.r2)*((1-P.r2)*y)
  let E3a := (m3-y/P.r3)*((1-P.r3)*x)
  let E2b := m2*(2*P.r2-1)*(x*y)
  let E3b := m3*(2*P.r3-1)*(x*y)
  let E11 := m11*(H-(1-s))
  have h0 : |E0| ≤ T1*(x*y) := by
    dsimp only [E0]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hx hy)]
    exact mul_le_mul_of_nonneg_right hm0 (mul_nonneg hx hy)
  have h2a : |E2a| ≤ 2*T2*y := by
    dsimp only [E2a]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hbox2.1 hy)]
    exact mul_le_mul hm2 (by simpa using mul_le_mul_of_nonneg_right hbox2.2 hy)
      (mul_nonneg hbox2.1 hy) (mul_nonneg (by norm_num) hT2)
  have h3a : |E3a| ≤ 2*T2*x := by
    dsimp only [E3a]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hbox3.1 hx)]
    exact mul_le_mul hm3 (by simpa using mul_le_mul_of_nonneg_right hbox3.2 hx)
      (mul_nonneg hbox3.1 hx) (mul_nonneg (by norm_num) hT2)
  have h2b : |E2b| ≤ (x/P.r2)*(x*y) := by
    dsimp only [E2b]
    rw [abs_mul, abs_mul, abs_of_nonneg hm2₀, abs_of_nonneg (mul_nonneg hx hy)]
    have h := mul_le_mul hm2q hK2 (abs_nonneg _) (div_nonneg hx P.r2_pos.le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)
  have h3b : |E3b| ≤ (y/P.r3)*(x*y) := by
    dsimp only [E3b]
    rw [abs_mul, abs_mul, abs_of_nonneg hm3₀, abs_of_nonneg (mul_nonneg hx hy)]
    have h := mul_le_mul hm3q hK3 (abs_nonneg _) (div_nonneg hy P.r3_pos.le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)
  have h11 : |E11| ≤ T2*(2*(x+y)) := by
    dsimp only [E11]
    rw [abs_mul, abs_of_nonneg hm11₀]
    exact mul_le_mul hm11q hH (abs_nonneg _) hT2
  have hcomb : s*(m11-oneOneLeading P) = E0+E2a+E3a+E2b+E3b+E11+R := by
    have hlead : s * oneOneLeading P = x*y*(1+(1-P.r2)/P.r2+(1-P.r3)/P.r3) := by
      change s * (x*y*(P.r2+P.r3-P.r2*P.r3)/(P.r2*P.r3*s)) = _
      field_simp [P.r2_pos.ne', P.r3_pos.ne', hs.ne']
      ring
    rw [mul_sub, hlead]
    dsimp only [E0,E2a,E3a,E2b,E3b,E11,H,s,x,y]
    linear_combination hbalance
  apply (le_div_iff₀ hs).mpr
  rw [mul_comm, ← abs_of_pos hs, ← abs_mul, hcomb]
  rcases abs_le.mp h0 with ⟨h0L,h0U⟩
  rcases abs_le.mp h2a with ⟨h2aL,h2aU⟩
  rcases abs_le.mp h3a with ⟨h3aL,h3aU⟩
  rcases abs_le.mp h2b with ⟨h2bL,h2bU⟩
  rcases abs_le.mp h3b with ⟨h3bL,h3bU⟩
  rcases abs_le.mp h11 with ⟨h11L,h11U⟩
  apply abs_le.mpr
  constructor
  · nlinarith only [h0L,h2aL,h3aL,h2bL,h3bL,h11L,hR₀,hR]
  · nlinarith only [h0U,h2aU,h3aU,h2bU,h3bU,h11U,hR]

private theorem light_quadrant_atom_error (π : PMF (ℕ × ℕ)) (E : Set (ℕ × ℕ))
    (q : ℕ × ℕ) (hq : q ∈ E) (k : ℕ)
    (hsub : E \ {q} ⊆ {r : ℕ × ℕ | k ≤ r.1+r.2}) :
    0 ≤ π.toMeasure.real E - (π q).toReal ∧
      π.toMeasure.real E - (π q).toReal ≤ π.toMeasure.real {r : ℕ × ℕ | k ≤ r.1+r.2} := by
  have he : E = ({q} : Set (ℕ × ℕ)) ∪ (E \ {q}) := by
    rw [union_comm, sdiff_union_of_subset (singleton_subset_iff.mpr hq)]
  have hd : Disjoint ({q} : Set (ℕ × ℕ)) (E \ {q}) := disjoint_sdiff_self_right
  have ha : π.toMeasure.real {q} = (π q).toReal := by
    rw [measureReal_def, π.toMeasure_apply_singleton _ .of_discrete]
  have hsum : π.toMeasure.real E - (π q).toReal = π.toMeasure.real (E \ {q}) := by
    have hm := (congrArg π.toMeasure.real he).trans (measureReal_union hd .of_discrete)
    linarith only [hm, ha]
  rw [hsum]
  exact ⟨measureReal_nonneg, measureReal_mono hsub⟩

/-- For actual independent Bernoulli arrivals in an invariant dominant
system, the error in the leading covariance is controlled by the first
three total-population tails. -/
theorem aloha_light_covariance_error (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1) (hA3 : ∀ᵐ n ∂A3.toMeasure, n ≤ 1)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n, (n : ℝ) ∂A3.toMeasure) = P.lam3) :
    let T := fun k => π.toMeasure.real {q : ℕ × ℕ | k ≤ q.1+q.2}
    |ProbabilityTheory.covariance priorityBusy2 priorityBusy3 π.toMeasure -
      (1+P.p1)*P.lam2*P.lam3 /
        (P.q1^2*(P.p2+P.p3-2*P.p2*P.p3))| ≤
      T 3 + (P.lam2*P.lam3*(T 1+P.lam2/P.r2+P.lam3/P.r3) +
        5*(P.lam2+P.lam3)*T 2+T 3)/(P.s2+P.s3) +
      T 2*(P.lam2/P.r2+P.lam3/P.r3)+(T 2)^2 := by
  intro T
  let a := P.lam2/P.r2
  let b := P.lam3/P.r3
  let m0 := (π (0,0)).toReal
  let m2 := (π (1,0)).toReal
  let m3 := (π (0,1)).toReal
  let m11 := (π (1,1)).toReal
  let t := π.toMeasure.real alohaQuadrant10
  let u := π.toMeasure.real alohaQuadrant01
  let v := π.toMeasure.real alohaQuadrant11
  have hT (k : ℕ) : 0 ≤ T k := measureReal_nonneg
  have hv₀ : 0 ≤ v := measureReal_nonneg
  have hv₂ : v ≤ T 2 :=
    measureReal_mono (fun q hq => by
      have hq' : 0 < q.1 ∧ 0 < q.2 := hq
      exact Nat.add_le_add (Nat.one_le_iff_ne_zero.mpr hq'.1.ne')
        (Nat.one_le_iff_ne_zero.mpr hq'.2.ne'))
  have hzero : ({q : ℕ × ℕ | 1 ≤ q.1+q.2}) = ({(0,0)} : Set (ℕ × ℕ))ᶜ := by
    ext ⟨n,k⟩
    simp
    omega
  have hm0 : |m0-1| ≤ T 1 := by
    have hmass : T 1 = 1-m0 := by
      unfold T
      rw [hzero, measureReal_compl .of_discrete, probReal_univ]
      rw [measureReal_def, π.toMeasure_apply_singleton _ .of_discrete]
    rw [hmass, ← abs_neg]
    rw [show -(m0-1) = 1-m0 by ring, abs_of_nonneg (hmass ▸ hT 1)]
  obtain ⟨d2₀,d2⟩ := light_quadrant_atom_error π alohaQuadrant10 (1,0)
    (by simp [alohaQuadrant10]) 2 (by
      rintro ⟨n,k⟩ hv
      have hh : 0 < n ∧ k = 0 := hv.1
      have ht : (n,k) ≠ (1,0) := hv.2
      have hn : n ≠ 1 := fun h => ht (Prod.ext h hh.2)
      change 2 ≤ n+k
      omega)
  obtain ⟨d3₀,d3⟩ := light_quadrant_atom_error π alohaQuadrant01 (0,1)
    (by simp [alohaQuadrant01]) 2 (by
      rintro ⟨n,k⟩ hv
      have hh : n = 0 ∧ 0 < k := hv.1
      have ht : (n,k) ≠ (0,1) := hv.2
      have hk : k ≠ 1 := fun h => ht (Prod.ext hh.1 h)
      change 2 ≤ n+k
      omega)
  obtain ⟨dv₀,dv⟩ := light_quadrant_atom_error π alohaQuadrant11 (1,1)
    (by simp [alohaQuadrant11]) 3 (by
      rintro ⟨n,k⟩ hv
      have hh : 0 < n ∧ 0 < k := hv.1
      have ht : (n,k) ≠ (1,1) := hv.2
      change 3 ≤ n+k
      by_cases hn : n = 1
      · have hk : k ≠ 1 := fun h => ht (Prod.ext hn h)
        omega
      · omega)
  change 0 ≤ t-m2 at d2₀
  change t-m2 ≤ T 2 at d2
  change 0 ≤ u-m3 at d3₀
  change u-m3 ≤ T 2 at d3
  change 0 ≤ v-m11 at dv₀
  change v-m11 ≤ T 3 at dv
  obtain ⟨ht,hu⟩ := aloha_light_busy_rate_identities P π A2 A3 hinv h2 h3 hm2 hm3
  change t + v = a + P.p3*v at ht
  change u + v = b + P.p2*v at hu
  have hp2 := sub_nonneg.mpr P.hp2_lt.le
  have hp3 := sub_nonneg.mpr P.hp3_lt.le
  have hm2a : m2 ≤ a := by nlinarith only [d2₀, ht, mul_nonneg hp3 hv₀]
  have hm3b : m3 ≤ b := by nlinarith only [d3₀, hu, mul_nonneg hp2 hv₀]
  have hm2' : |m2-a| ≤ 2*T 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hm2a)]
    nlinarith only [d2, ht, hv₂, mul_nonneg P.hp3_pos.le hv₀]
  have hm3' : |m3-b| ≤ 2*T 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hm3b)]
    nlinarith only [d3, hu, hv₂, mul_nonneg P.hp2_pos.le hv₀]
  obtain ⟨h20,h21⟩ := aloha_one_bit_arrival_masses A2 hA2 hm2
  obtain ⟨h30,h31⟩ := aloha_one_bit_arrival_masses A3 hA3 hm3
  have hm2one : P.lam2 ≤ 1 := sub_nonneg.mp (h20 ▸ ENNReal.toReal_nonneg)
  have hm3one : P.lam3 ≤ 1 := sub_nonneg.mp (h30 ▸ ENNReal.toReal_nonneg)
  obtain ⟨K0,K2,K3,K11⟩ := aloha_light_one_one_low_slots P A2 A3 h21 h31 h20 h30
  obtain ⟨R,hR0,hR,hbal⟩ := aloha_light_one_one_balance_remainder P π A2 A3 hinv hA2 hA3 hm2 hm3
  rw [K0,K2,K3,K11] at hbal
  have hj := aloha_light_joint_atom_estimate P hm2one hm3one hm0 hm2' hm3'
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm2a hm3b ENNReal.toReal_nonneg
    ((sub_nonneg.mp dv₀).trans hv₂) hR0 hR hbal
  have hdiff : |v-oneOneLeading P| ≤ T 3 +
      (P.lam2*P.lam3*(T 1+a+b) + 5*(P.lam2+P.lam3)*T 2+T 3)/(P.s2+P.s3) := by
    rw [show v-oneOneLeading P = (v-m11)+(m11-oneOneLeading P) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by simpa [abs_of_nonneg dv₀] using dv) hj)
  have ha : 0 ≤ a := div_nonneg P.hlam2_pos.le P.r2_pos.le
  have hb : 0 ≤ b := div_nonneg P.hlam3_pos.le P.r3_pos.le
  have hprod₀ : 0 ≤ (t+v)*(u+v)-a*b := by
    rw [sub_nonneg, ht, hu]
    exact mul_le_mul (le_add_of_nonneg_right (mul_nonneg P.hp3_pos.le hv₀))
      (le_add_of_nonneg_right (mul_nonneg P.hp2_pos.le hv₀)) hb
      (add_nonneg ha (mul_nonneg P.hp3_pos.le hv₀))
  have hp2v : P.p2*v ≤ T 2 := (mul_le_of_le_one_left hv₀ P.hp2_lt.le).trans hv₂
  have hp3v : P.p3*v ≤ T 2 := (mul_le_of_le_one_left hv₀ P.hp3_lt.le).trans hv₂
  have hprod : (t+v)*(u+v)-a*b ≤ T 2*(a+b)+(T 2)^2 := by
    rw [ht,hu]
    have hmul := mul_le_mul (add_le_add (le_refl a) hp3v) (add_le_add (le_refl b) hp2v)
      (add_nonneg hb (mul_nonneg P.hp2_pos.le hv₀)) (add_nonneg ha (hT 2))
    nlinarith only [hmul]
  have hcoef : oneOneLeading P-a*b =
      (1+P.p1)*P.lam2*P.lam3 /
        (P.q1^2*(P.p2+P.p3-2*P.p2*P.p3)) := by
    have hleading : oneOneLeading P = P.lam2*P.lam3 *
        ((P.r2+P.r3-P.r2*P.r3)/(P.r2*P.r3*(P.s2+P.s3))) := by
      unfold oneOneLeading
      ring
    have hab : a*b = P.lam2*P.lam3 * (1/(P.r2*P.r3)) := by
      dsimp only [a,b]
      rw [div_mul_div_comm, mul_one_div]
    rw [hleading, hab, ← mul_sub, aloha_light_covariance_coefficient]
    ring
  rw [← hcoef, priority_occupancy_covariance]
  change |v - (t+v)*(u+v) - (oneOneLeading P-a*b)| ≤ _
  rw [show v - (t+v)*(u+v) - (oneOneLeading P-a*b) =
    (v-oneOneLeading P) - ((t+v)*(u+v)-a*b) by ring]
  have h := (norm_sub_le (v-oneOneLeading P) ((t+v)*(u+v)-a*b)).trans
    (add_le_add (by simpa only [Real.norm_eq_abs] using hdiff)
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hprod₀] using hprod))
  simpa only [Real.norm_eq_abs, add_assoc] using h

/-- The difference between the service gap and occupancy covariance
scaled by the access probabilities is a third-order product at light load. -/
theorem aloha_light_service_covariance_error {P : Params3} (S : StationaryQuadrants P)
    (ha : P.a2 + P.a3 < 1 / 2) :
    |P.mu1Ind-S.mu1-P.p1*P.p2*P.p3*S.covI2I3| ≤
      (S.xColl+4*P.a2*P.a3) * (P.a2+P.a3+S.xColl+4*P.a2*P.a3) := by
  let r := 1-P.a2-P.a3
  let d := P.discDelta
  let y := P.xMinusInd
  let x := S.xColl
  have ha₂ : 0 < P.a2 := div_pos P.hlam2_pos P.q1_pos
  have ha₃ : 0 < P.a3 := div_pos P.hlam3_pos P.q1_pos
  have hr : (1/2 : ℝ) ≤ r := by dsimp only [r]; linarith
  have hd : 0 < d := by
    unfold d Params3.discDelta
    nlinarith only [ha, ha₂, ha₃, sq_nonneg (P.a2-P.a3)]
  have hs := Real.sq_sqrt hd.le
  have hsr : Real.sqrt d ≤ r := by
    by_contra! ht
    have hsq := mul_self_lt_mul_self (by linarith only [hr] : 0 ≤ r) ht
    dsimp only [d, Params3.discDelta, r] at hs hsq
    nlinarith only [hs, hsq, mul_pos ha₂ ha₃]
  have hy : y = (r-Real.sqrt d)/2 := rfl
  have hy₀ : 0 ≤ y := by linarith only [hy, hsr]
  have hx₀ : 0 ≤ x := mul_nonneg (mul_nonneg P.hp2_pos.le P.hp3_pos.le) S.hpi11_nonneg
  have hy4 : y ≤ 4*P.a2*P.a3 := by
    have he : y*(r+Real.sqrt d) = 2*P.a2*P.a3 := by
      rw [hy]
      dsimp only [d, Params3.discDelta, r] at hs ⊢
      nlinarith only [hs]
    have hb : (1/2 : ℝ) ≤ r+Real.sqrt d := hr.trans (le_add_of_nonneg_right (Real.sqrt_nonneg d))
    nlinarith only [he, mul_le_mul_of_nonneg_left hb hy₀]
  have ⟨_, _, _, hmu, hquad⟩ := prop1_part1 S
  have ⟨_, _, hfac⟩ := quadF_roots (show 0 < P.discDelta from hd)
  have hcov : P.p2*P.p3*S.covI2I3 = (x-y)*(P.xPlusInd-x) := by
    rw [hfac S.xColl] at hquad
    dsimp only [x,y]
    linear_combination hquad
  have hdiff : P.mu1Ind-S.mu1 = P.p1*(x-y) := by
    rw [hmu]
    dsimp only [Params3.mu1Ind, x, y]
    ring
  have hplus : P.xPlusInd = r-y := by
    dsimp only [Params3.xPlusInd, r, y, Params3.xMinusInd]
    ring
  have hrem : P.mu1Ind-S.mu1-P.p1*P.p2*P.p3*S.covI2I3 =
      P.p1*(x-y)*(P.a2+P.a3+x+y) := by
    rw [hdiff, show P.p1*P.p2*P.p3*S.covI2I3 = P.p1*(P.p2*P.p3*S.covI2I3) by ring,
      hcov,hplus]
    dsimp only [r]
    ring
  have hxy : |x-y| ≤ x+y := by
    apply abs_le.mpr
    exact ⟨by linarith only [hx₀], by linarith only [hy₀]⟩
  have hn : 0 ≤ P.a2+P.a3+x+y := by positivity
  rw [hrem, abs_mul, abs_mul, abs_of_nonneg P.hp1_nonneg, abs_of_nonneg hn]
  calc
    _ ≤ (1*(x+y))*(P.a2+P.a3+x+y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul P.hp1_lt.le hxy (abs_nonneg _) zero_le_one) hn
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul (by linarith only [hy4]) (by linarith only [hy4]) hn (by positivity)

/-- The access coefficient in the leading service-gap term increases
strictly with user 2's access probability. -/
theorem aloha_light_access_coefficient_increases {p p' q : ℝ}
    (hp : 0 < p) (hpp : p < p') (hp' : p' < 1) (hq : 0 < q) (hq' : q < 1) :
    p*q/(p+q-2*p*q) < p'*q/(p'+q-2*p'*q) := by
  have hD (x : ℝ) (hx : 0 < x) (hx' : x < 1) : 0 < x+q-2*x*q := by
    nlinarith only [mul_pos hx (sub_pos.mpr hq'), mul_pos hq (sub_pos.mpr hx')]
  apply (div_lt_div_iff₀ (hD p hp (hpp.trans hp')) (hD p' (hp.trans hpp) hp')).mpr
  nlinarith only [mul_pos (sq_pos_of_pos hq) (sub_pos.mpr hpp)]

/-- Two cubic remainder estimates around the same independent service
give strict finite-difference service monotonicity for sufficiently
small positive traffic. -/
theorem aloha_light_strict_of_cubic_remainders
    {ε actual actual' independent coeff coeff' K K' : ℝ}
    (hε : 0 < ε) (hgap : (K+K')*ε < coeff'-coeff)
    (h : |independent-actual-coeff*ε^2| ≤ K*ε^3)
    (h' : |independent-actual'-coeff'*ε^2| ≤ K'*ε^3) :
    actual' < actual := by
  have hscale := mul_lt_mul_of_pos_right hgap (sq_pos_of_pos hε)
  nlinarith only [(abs_le.mp h).2, (abs_le.mp h').1, hscale]

/-- The tail-controlled covariance remainder becomes a uniform
cubic bound as soon as the first three population tails are scaled. -/
theorem aloha_light_scale_covariance_error (P : Params3)
    {ε α₂ α₃ T₁ T₂ T₃ U₁ U₂ U₃ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hRate2 : P.lam2 = ε * α₂) (hRate3 : P.lam3 = ε * α₃)
    (hT₁ : T₁ ≤ U₁*ε) (hT₂₀ : 0 ≤ T₂) (hT₂ : T₂ ≤ U₂*ε^2)
    (hT₃ : T₃ ≤ U₃*ε^3) :
    T₃ + (P.lam2*P.lam3*(T₁+P.lam2/P.r2+P.lam3/P.r3) +
        5*(P.lam2+P.lam3)*T₂+T₃)/(P.s2+P.s3) +
      T₂*(P.lam2/P.r2+P.lam3/P.r3)+T₂^2 ≤
      (U₃ + (α₂*α₃*(U₁+α₂/P.r2+α₃/P.r3)+5*(α₂+α₃)*U₂+U₃)/(P.s2+P.s3) +
        U₂*(α₂/P.r2+α₃/P.r3)+U₂^2)*ε^3 := by
  let x := α₂/P.r2
  let y := α₃/P.r3
  let s := P.s2+P.s3
  have hs : 0 < s := add_pos P.s2_pos P.s3_pos
  have hx : 0 ≤ x := div_nonneg hα₂.le P.r2_pos.le
  have hy : 0 ≤ y := div_nonneg hα₃.le P.r3_pos.le
  have hscale₂ : P.lam2/P.r2 = ε*x := by rw [hRate2, mul_div_assoc]
  have hscale₃ : P.lam3/P.r3 = ε*y := by rw [hRate3, mul_div_assoc]
  have hU₂ : 0 ≤ U₂ := nonneg_of_mul_nonneg_left (hT₂₀.trans hT₂) (sq_pos_of_pos hε)
  have hfirst : P.lam2*P.lam3*(T₁+P.lam2/P.r2+P.lam3/P.r3) ≤
      α₂*α₃*(U₁+x+y)*ε^3 := by
    have hb : T₁+P.lam2/P.r2+P.lam3/P.r3 ≤ ε*(U₁+x+y) := by
      rw [hscale₂,hscale₃]
      nlinarith only [hT₁]
    have hc := mul_le_mul_of_nonneg_left hb (mul_nonneg P.hlam2_pos.le P.hlam3_pos.le)
    rw [hRate2,hRate3] at hc ⊢
    nlinarith only [hc]
  have hsecond : 5*(P.lam2+P.lam3)*T₂ ≤ 5*(α₂+α₃)*U₂*ε^3 := by
    have h := mul_le_mul_of_nonneg_left hT₂
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (add_nonneg P.hlam2_pos.le P.hlam3_pos.le))
    rw [hRate2,hRate3] at h ⊢
    nlinarith only [h]
  have hthird : T₂*(P.lam2/P.r2+P.lam3/P.r3) ≤ U₂*(x+y)*ε^3 := by
    have h := mul_le_mul_of_nonneg_right hT₂
      (add_nonneg (div_nonneg P.hlam2_pos.le P.r2_pos.le) (div_nonneg P.hlam3_pos.le P.r3_pos.le))
    rw [hscale₂,hscale₃] at h ⊢
    nlinarith only [h]
  have hsq : T₂^2 ≤ U₂^2*ε^3 := by
    have h := pow_le_pow_left₀ hT₂₀ hT₂ 2
    have hε₃ : ε^4 ≤ ε^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hε₁ (pow_nonneg hε.le 3)]
    nlinarith only [h, mul_le_mul_of_nonneg_left hε₃ (sq_nonneg U₂)]
  have hfrac : (P.lam2*P.lam3*(T₁+P.lam2/P.r2+P.lam3/P.r3)+
      5*(P.lam2+P.lam3)*T₂+T₃)/s ≤
      (α₂*α₃*(U₁+x+y)+5*(α₂+α₃)*U₂+U₃)/s*ε^3 := by
    rw [div_mul_eq_mul_div₀]
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith only [hfirst,hsecond,hT₃]
  change T₃ + (P.lam2*P.lam3*(T₁+P.lam2/P.r2+P.lam3/P.r3)+
      5*(P.lam2+P.lam3)*T₂+T₃)/s +
      T₂*(P.lam2/P.r2+P.lam3/P.r3)+T₂^2 ≤
      (U₃+(α₂*α₃*(U₁+x+y)+5*(α₂+α₃)*U₂+U₃)/s+U₂*(x+y)+U₂^2)*ε^3
  nlinarith only [hT₃,hfrac,hthird,hsq]

/-- The tail constant at scale ε depends only on the fixed accesses
and the two arrival-rate slopes. -/
def alohaLightTailConstant (P : Params3) (α₂ α₃ : ℝ) (k : ℕ) : ℝ :=
  (13/2 : ℝ) * (4*(α₂+α₃)/alohaLightServiceFloor P)^k

def alohaLightCovarianceConstant (P : Params3) (α₂ α₃ : ℝ) : ℝ :=
  let U := alohaLightTailConstant P α₂ α₃
  let S := α₂/P.r2+α₃/P.r3
  U 3 + (α₂*α₃*(U 1+S)+5*(α₂+α₃)*U 2+U 3)/(P.s2+P.s3)+U 2*S+(U 2)^2

/-- The covariance expansion on the actual Bernoulli slot has an
explicit cubic remainder uniform over sufficiently small positive traffic. -/
theorem aloha_light_actual_covariance_cubic (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1) (hA3 : ∀ᵐ n ∂A3.toMeasure, n ≤ 1)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    {ε α₂ α₃ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hRate2 : P.lam2 = ε * α₂) (hRate3 : P.lam3 = ε * α₃)
    (hsmall : 16*(α₂+α₃)*ε ≤ alohaLightServiceFloor P) :
    |ProbabilityTheory.covariance priorityBusy2 priorityBusy3 π.toMeasure -
      (1+P.p1)*P.lam2*P.lam3/(P.q1^2*(P.p2+P.p3-2*P.p2*P.p3))| ≤
      alohaLightCovarianceConstant P α₂ α₃ * ε^3 := by
  let T := fun k => π.toMeasure.real {q : ℕ × ℕ | k ≤ q.1+q.2}
  let U := alohaLightTailConstant P α₂ α₃
  have ht (k : ℕ) : T k ≤ U k * ε^k := by
    have h := aloha_small_load_total_tail P π A2 A3 hinv hA2 hA3 hm2 hm3
      hε hα₂ hα₃ hRate2 hRate3 hsmall k
    change _ ≤ (13/2 : ℝ) * (4*(α₂+α₃)*ε/alohaLightServiceFloor P)^k at h
    rw [mul_comm (4*(α₂+α₃)) ε, mul_div_assoc, mul_pow] at h
    convert h using 1 <;> dsimp only [T,U,alohaLightTailConstant] <;> ring
  have hc := aloha_light_covariance_error P π A2 A3 hinv hA2 hA3 h2 h3 hm2 hm3
  have h₁ : T 1 ≤ U 1*ε := by simpa only [pow_one] using ht 1
  have hs := aloha_light_scale_covariance_error P hε hε₁ hα₂ hα₃ hRate2 hRate3
    h₁ (measureReal_nonneg : 0 ≤ T 2) (ht 2) (ht 3)
  exact hc.trans (by simpa [alohaLightCovarianceConstant, U, add_assoc, mul_add] using hs)

def alohaLightServiceConstant (P : Params3) (α₂ α₃ : ℝ) : ℝ :=
  let X := alohaLightTailConstant P α₂ α₃ 2 + 4*(α₂/P.q1)*(α₃/P.q1)
  X*(α₂/P.q1+α₃/P.q1+X) + P.p1*P.p2*P.p3*alohaLightCovarianceConstant P α₂ α₃

/-- The actual independent-service gap has the printed leading term
and a cubic remainder with a fixed-access constant. -/
theorem aloha_light_actual_service_cubic (P : Params3) (π : PMF (ℕ × ℕ)) (A2 A3 : PMF ℕ)
    (hinv : π.bind (alohaAccessBitSlotLaw P A2 A3) = π)
    (hA2 : ∀ᵐ n ∂A2.toMeasure, n ≤ 1) (hA3 : ∀ᵐ n ∂A3.toMeasure, n ≤ 1)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hm2 : (∫ n, (n : ℝ) ∂A2.toMeasure) = P.lam2)
    (hm3 : (∫ n, (n : ℝ) ∂A3.toMeasure) = P.lam3)
    (hB : P.Branch1 ∨ P.Branch2)
    {ε α₂ α₃ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃)
    (hRate2 : P.lam2 = ε * α₂) (hRate3 : P.lam3 = ε * α₃)
    (hsmall : 16*(α₂+α₃)*ε ≤ alohaLightServiceFloor P) :
    let S := alohaStationaryQuadrantsOfInvariant P π A2 A3 hinv h2 h3 hm2 hm3 hB
    |P.mu1Ind-S.mu1-P.p1*P.p2*P.p3*(1+P.p1)*P.lam2*P.lam3/
      (P.q1^2*(P.p2+P.p3-2*P.p2*P.p3))| ≤ alohaLightServiceConstant P α₂ α₃*ε^3 := by
  intro S
  let U := alohaLightTailConstant P α₂ α₃ 2
  let a := α₂/P.q1
  let b := α₃/P.q1
  let X := U+4*a*b
  let c := P.p1*P.p2*P.p3
  let L := (1+P.p1)*P.lam2*P.lam3/(P.q1^2*(P.p2+P.p3-2*P.p2*P.p3))
  have ha : 0 ≤ a := div_nonneg hα₂.le P.q1_pos.le
  have hb : 0 ≤ b := div_nonneg hα₃.le P.q1_pos.le
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg P.hp1_nonneg P.hp2_pos.le) P.hp3_pos.le
  have hs : alohaLightServiceFloor P < P.q1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) P.s2_add_s3_lt_q1
  have hsum : P.a2+P.a3 < 1/2 := by
    rw [Params3.a2, Params3.a3, ← add_div]
    apply (div_lt_iff₀ P.q1_pos).mpr
    rw [hRate2,hRate3]
    nlinarith only [hsmall, hs, P.q1_pos]
  have hsa : P.a2 = ε*a := by rw [Params3.a2,hRate2,mul_div_assoc]
  have hsb : P.a3 = ε*b := by rw [Params3.a3,hRate3,mul_div_assoc]
  have htail := aloha_small_load_total_tail P π A2 A3 hinv hA2 hA3 hm2 hm3
    hε hα₂ hα₃ hRate2 hRate3 hsmall 2
  have ht : π.toMeasure.real {q : ℕ × ℕ | 2 ≤ q.1+q.2} ≤ U*ε^2 := by
    rw [mul_comm (4*(α₂+α₃)) ε, mul_div_assoc, mul_pow] at htail
    convert htail using 1 <;> dsimp only [U,alohaLightTailConstant] <;> ring
  have hv : S.pi11 ≤ U*ε^2 := by
    have hm : π.toMeasure.real alohaQuadrant11 ≤ π.toMeasure.real {q : ℕ × ℕ | 2 ≤ q.1+q.2} :=
      measureReal_mono (by
        intro q hq
        have h : 0 < q.1 ∧ 0 < q.2 := hq
        change 2 ≤ q.1+q.2
        omega)
    exact hm.trans ht
  have hX₀ : 0 ≤ X := by
    have hU := nonneg_of_mul_nonneg_left (S.hpi11_nonneg.trans hv) (sq_pos_of_pos hε)
    exact add_nonneg hU (mul_nonneg (mul_nonneg (by norm_num) ha) hb)
  have hx : S.xColl ≤ U*ε^2 := by
    have hp : P.p2*P.p3 ≤ 1 := by
      simpa using mul_le_mul P.hp2_lt.le P.hp3_lt.le P.hp3_pos.le (zero_le_one : (0 : ℝ) ≤ 1)
    exact (mul_le_of_le_one_left S.hpi11_nonneg hp).trans hv
  have hx₀ : 0 ≤ S.xColl := mul_nonneg (mul_nonneg P.hp2_pos.le P.hp3_pos.le) S.hpi11_nonneg
  have hxscale : S.xColl+4*P.a2*P.a3 ≤ X*ε^2 := by
    rw [hsa,hsb]
    dsimp only [X]
    nlinarith only [hx]
  have hsumscale : P.a2+P.a3+S.xColl+4*P.a2*P.a3 ≤ (a+b+X)*ε := by
    have hεsq : ε^2 ≤ ε := by
      nlinarith only [mul_le_mul_of_nonneg_right hε₁ hε.le]
    have hw := hxscale.trans (mul_le_mul_of_nonneg_left hεsq hX₀)
    rw [hsa,hsb] at hw ⊢
    nlinarith only [hw]
  have herror : |P.mu1Ind-S.mu1-c*S.covI2I3| ≤ X*(a+b+X)*ε^3 := by
    have h := aloha_light_service_covariance_error S hsum
    refine h.trans ?_
    have hP12 := add_nonneg P.a2_pos.le P.a3_pos.le
    have hAlt := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) P.a2_pos.le) P.a3_pos.le
    have hm := mul_le_mul hxscale hsumscale
      (add_nonneg (add_nonneg hP12 hx₀) hAlt) (mul_nonneg hX₀ (sq_nonneg ε))
    nlinarith only [hm]
  have hcov := aloha_light_actual_covariance_cubic P π A2 A3 hinv hA2 hA3 h2 h3 hm2 hm3
    hε hε₁ hα₂ hα₃ hRate2 hRate3 hsmall
  have hcovEq :
      ProbabilityTheory.covariance priorityBusy2 priorityBusy3 π.toMeasure = S.covI2I3 :=
    (aloha_invariant_quadrant_statistics P π A2 A3 hinv h2 h3 hm2 hm3 hB).1
  rw [hcovEq] at hcov
  change |S.covI2I3-L| ≤ _ at hcov
  have he : (P.mu1Ind-S.mu1-c*S.covI2I3) + c*(S.covI2I3-L) =
      P.mu1Ind-S.mu1-c*L := by ring
  change |P.mu1Ind-S.mu1-P.p1*P.p2*P.p3*(1+P.p1)*P.lam2*P.lam3/
    (P.q1^2*(P.p2+P.p3-2*P.p2*P.p3))| ≤ _
  rw [show P.p1*P.p2*P.p3*(1+P.p1)*P.lam2*P.lam3/
      (P.q1^2*(P.p2+P.p3-2*P.p2*P.p3)) = c*L by dsimp only [c,L]; ring, ←he]
  have hmul : |c*(S.covI2I3-L)| ≤ c*(alohaLightCovarianceConstant P α₂ α₃*ε^3) := by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hcov hc
  have hr := (abs_add_le (P.mu1Ind-S.mu1-c*S.covI2I3) (c*(S.covI2I3-L))).trans
    (add_le_add herror hmul)
  simpa only [alohaLightServiceConstant, X,a,b,U,c,add_mul,mul_assoc] using hr

/-- The independent comparison service is independent of the ordinary
users' access caps when the dominant access and the rates are fixed. -/
theorem aloha_light_independent_service_eq {P P' : Params3}
    (hp : P.p1 = P'.p1) (h2 : P.lam2 = P'.lam2) (h3 : P.lam3 = P'.lam3) :
    P.mu1Ind = P'.mu1Ind := by
  simp [Params3.mu1Ind, Params3.xMinusInd, Params3.discDelta, Params3.a2, Params3.a3,
    Params3.q1, hp, h2, h3]

/-- A positive interval of strict finite-difference monotonicity follows
from the two uniform cubic remainder bounds with common independent
service and distinct leading coefficients. -/
theorem aloha_light_local_sensitivity_of_cubic
    (actual actual' independent : ℝ → ℝ)
    {δ coeff coeff' K K' : ℝ} (hδ : 0 < δ) (hcoeff : coeff < coeff')
    (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (h : ∀ ε, 0 < ε → ε < δ →
      |independent ε-actual ε-coeff*ε^2| ≤ K*ε^3)
    (h' : ∀ ε, 0 < ε → ε < δ →
      |independent ε-actual' ε-coeff'*ε^2| ≤ K'*ε^3) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → actual' ε < actual ε := by
  let U := K+K'+1
  have hU : 0 < U := by dsimp only [U]; linarith
  let ε₀ := min δ ((coeff'-coeff)/U)
  refine ⟨ε₀, lt_min hδ (div_pos (sub_pos.mpr hcoeff) hU), ?_⟩
  intro ε hε hlt
  have hltδ : ε < δ := hlt.trans_le (min_le_left _ _)
  have hgap : (K+K')*ε < coeff'-coeff := by
    have hh := (lt_div_iff₀ hU).mp (hlt.trans_le (min_le_right _ _))
    dsimp only [U] at hh
    nlinarith only [hh,hε]
  exact aloha_light_strict_of_cubic_remainders hε hgap (h ε hε hltδ) (h' ε hε hltδ)

open Lean Elab Command in
run_cmd do
  for n in [``aloha_light_joint_atom_estimate, ``aloha_light_covariance_error,
      ``aloha_light_service_covariance_error, ``aloha_light_access_coefficient_increases,
      ``aloha_light_strict_of_cubic_remainders, ``aloha_light_scale_covariance_error,
      ``alohaLightTailConstant, ``alohaLightCovarianceConstant, ``aloha_light_actual_covariance_cubic,
      ``alohaLightServiceConstant, ``aloha_light_actual_service_cubic,
      ``aloha_light_independent_service_eq, ``aloha_light_local_sensitivity_of_cubic] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
