import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.MatchCapture

/-! Exact individual and maximum queue exponents for a common slot law.
Both the saturated jump set and stationary tails refer to this same kernel. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
open Set Real Filter Topology Finset Coalition
variable {N : ℕ} {Ω : Type*} {x y p : ℝ}
variable {P : Stationary (State N) Ω} {A : ArrivalLaw} {μ : ℕ → ℝ}

theorem geometric {qe α : ℝ} (C : Capture P A (geomCaptureMu qe α p)) (hs : C.Slot)
    (hN : 2 ≤ N) (hqe : 0 < qe) (hp : 0 < p) (ha : 0 < 1-p*(1-α))
    (hx : y < x) (hy : 1 ≤ y) (hxR : ↑x < A.radius)
    (i : Fin N) (hi : (C.full i).inside x (fun _ => y))
    (hm : x ∈ upperBounds (C.full i).domain)
    (ht : (1 - x⁻¹) * (1 - (1 - p*(1-α)) ^ (N - 1)) ≥
      ((N - 1 : ℕ) : ℝ) * (1 - p*(1-α)) ^ (N - 1) * (1 - y⁻¹))
    (Z : State N → ℕ) (hz : ∀ q, q i ≤ Z q) (hz' : ∀ q, ∃ j, Z q ≤ q j) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (P.tail Z n))) atTop (𝓝 (log x)) := by
  have hy' := zero_lt_one.trans_le hy
  have hf := C.faces (hy'.trans hx) hy' hxR (lt_trans (WithTop.coe_lt_coe.mpr hx) hxR)
  obtain ⟨d,hd,hd'⟩ := C.down hs hx hy i
  exact Coalition.geometric A hN hqe hp ha hx hy hxR hf hd' hd (C.full_coupled hs i)
    hm (C.last hx hy hxR i hi) ht Z hz hz'

theorem bump (C : Capture P A (collisionMu p)) (hs : C.Slot)
    (hN : 3 ≤ N) (hp0 : 0 < p) (hp1 : p < 1) (hp0A : 0 < A.p0)
    (hx : y < x) (hxR : (↑x : WithTop ℝ) < A.radius) (hy : 1 ≤ y)
    (i : Fin N) (hi : (C.full i).inside x (fun _ => y))
    (hm : x ∈ upperBounds (C.full i).domain)
    (hPhi11 : collisionFace A N p x y 1 < 1)
    (hStay : phiStay A N p x < 1)
    (hbump : (collisionFace A N p x y 0 - 1) / (1 - phiStay A N p x) <
      y * (1 - collisionFace A N p x y 1) / (A.mgf x * p * (1 - p) * A.p0 ^ (N - 1)))
    (Z : State N → ℕ) (hz : ∀ q, q i ≤ Z q) (hz' : ∀ q, ∃ j, Z q ≤ q j) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (P.tail Z n))) atTop (𝓝 (log x)) := by
  have hy' := zero_lt_one.trans_le hy
  have hf := C.faces (hy'.trans hx) hy' hxR (lt_trans (WithTop.coe_lt_coe.mpr hx) hxR)
  obtain ⟨d,hd,hd'⟩ := C.down hs hx hy i
  exact Coalition.bump A hN hp0 hp1 hp0A hx hxR hy hf hd' hd
    (fun q j hj => C.clear hx hy hxR q j hj rfl) (C.full_coupled hs i)
    hm (C.last hx hy hxR i hi) hPhi11 hStay hbump Z hz hz'

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
end
