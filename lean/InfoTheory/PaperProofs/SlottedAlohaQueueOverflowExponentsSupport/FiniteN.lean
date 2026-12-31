import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Meet

/-! The exact rates at finite N from conditional face laws, the stated
endpoint tests, and the interior jump sublevel set. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Coalition
open Set Real Filter Topology Finset
variable {R Ω : Type*} [Fintype R] {x y d p : ℝ} {J : Jumps R Ω}
variable {N : ℕ} {L : Stationary (State N) Ω} {i : Fin N} {Y : State N → R → ℕ}
variable {b : ℕ → ℝ}

theorem geometric (A : ArrivalLaw) (hN : 2 ≤ N)
    {qe α : ℝ} (hqe : 0 < qe) (hp : 0 < p) (ha : 0 < 1-p*(1-α))
    (hx : y < x) (hy : 1 ≤ y) (hxR : ↑x < A.radius)
    (hf : Faces L x y (fun m => phi1mCapture A N m (geomCaptureMu qe α p m) x y) b)
    (hd : Down L x y d) (hd' : 0 < d)
    (h : Coupled L J (fun q => q i) Y) (hm : x ∈ upperBounds J.domain)
    (hlast : phi1mCapture A N (N-1) (geomCaptureMu qe α p (N-1)) x y ≤ 1)
    (ht : (1 - x⁻¹) * (1 - (1 - p*(1-α)) ^ (N - 1)) ≥
      ((N - 1 : ℕ) : ℝ) * (1 - p*(1-α)) ^ (N - 1) * (1 - y⁻¹))
    (Z : State N → ℕ) (hz : ∀ q, q i ≤ Z q) (hz' : ∀ q, ∃ j, Z q ≤ q j) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (L.tail Z n))) atTop (𝓝 (log x)) := by
  have hx' := hy.trans_lt hx
  have hyR := lt_trans (WithTop.coe_lt_coe.mpr hx) hxR
  have he := (thm8_part3_exact_N_cond_iff A N hN (alpha:=α) hqe hp hx' hxR hy hyR).mp ht
  refine meet h hx'.le hm Z hz (weak_faces L hx hy hf hd hd' ?_ Z hz' (tail_pos h Z hz))
  have hp' (m : ℕ) (_ : m ≤ N-1) : 0 < geomCaptureMu qe α p m := by
    unfold geomCaptureMu;positivity
  have hl (m : ℕ) (_ : m+2 ≤ N-1) :
      geomCaptureMu qe α p m * geomCaptureMu qe α p (m+2) ≤ geomCaptureMu qe α p (m+1)^2 := by
    unfold geomCaptureMu
    simp only [pow_add]
    exact le_of_eq (by ring)
  intro m hm'
  exact (thm8_part1_logconcave_collapse A N hN _ hp' hl hx' hxR hy hyR m hm').trans
    (max_le (he.trans hlast) hlast)

theorem bump (A : ArrivalLaw) (hN : 3 ≤ N)
    (hp0 : 0 < p) (hp1 : p < 1) (hp0A : 0 < A.p0)
    (hx : y < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y)
    (hf : Faces L x y (collisionFace A N p x y) b)
    (hd : Down L x y d) (hd' : 0 < d)
    (hclear : ∀ q j, 0 < q j → marked L x y q j ≤ Clearing A N p x y (active q-1))
    (h : Coupled L J (fun q => q i) Y) (hm : x ∈ upperBounds J.domain)
    (hlast : collisionFace A N p x y (N-1) ≤ 1)
    (hPhi11 : collisionFace A N p x y 1 < 1)
    (hStay : phiStay A N p x < 1)
    (hbump : (collisionFace A N p x y 0 - 1) / (1 - phiStay A N p x) <
      y * (1 - collisionFace A N p x y 1) / (A.mgf x * p * (1 - p) * A.p0 ^ (N - 1)))
    (Z : State N → ℕ) (hz : ∀ q, q i ≤ Z q) (hz' : ∀ q, ∃ j, Z q ≤ q j) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (L.tail Z n))) atTop (𝓝 (log x)) :=
  meet h (hy.trans hx.le) hm Z hz (bump_lower L A hN hp0 hp1 hp0A hx hxR hy hf hd hd'
    hclear hlast hPhi11 hStay hbump Z hz' (tail_pos h Z hz))

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Coalition
end
