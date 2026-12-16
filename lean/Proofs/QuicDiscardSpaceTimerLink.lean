import Expected.QuicDiscardSpaceTimer
import Proofs.QuicDiscardSpaceBinding

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (setup)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

theorem timerFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.timer.target pr) = Artifact.entry (timerProfile pr) ∧
    (Site.timer.edge pr).site = Artifact.callPC (timerProfile pr) 0 (timerSite pr) ∧
    BitVec.ofNat 64 pr.callLength = PTOPeriod.Linked.callLength (timerProfile pr) ∧
    partOf pr (timerBlock pr) = true := by
  cases pr <;> refine ⟨rfl,rfl,rfl,by decide +kernel⟩

namespace TimerPlacement

theorem entry (u : TimerPlacement d) : u.load.base = (d.load .timer).actualEntry := by
  unfold SetLossTimer.RFC9002.Registered.Load.base
  rw [u.slide,(d.load _).entryIdentity,d.destination,(timerFacts pr).1]

theorem call (u : TimerPlacement d) :
    Artifact.callPC (timerProfile pr) u.load.slide u.load.site = (d.load .timer).actualCall := by
  rw [u.site,u.slide,(d.load _).callIdentity,d.call,(timerFacts pr).2.1]
  unfold Artifact.callPC
  bv_omega

theorem link (u : TimerPlacement d) : u.load.ret = continuation (d.load .timer) := by
  unfold SetLossTimer.RFC9002.Registered.Load.ret Artifact.returnPC continuation
  rw [u.call,(timerFacts pr).2.2.1]

theorem caller (u : TimerPlacement d) (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    let pc := Artifact.callPC (timerProfile pr) u.load.slide u.load.site -
      BitVec.ofNat 64 (setup (timerProfile pr) u.load.site).length
    let text := setup (timerProfile pr) u.load.site ++ u.load.site.call ++ u.load.site.continuation
    let r := Region.mk pc text.length
    r.Valid ∧ p.ram.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧ readsImage read pc text := by
  have eq : Artifact.callPC (timerProfile pr) u.load.slide u.load.site -
      BitVec.ofNat 64 (setup (timerProfile pr) u.load.site).length =
      (timerBlock pr).1 + (d.load .timer).slide := by
    rw [u.site,u.slide]
    unfold timerBlock Artifact.callPC
    dsimp only
    bv_omega
  dsimp only
  rw [eq,u.site]
  exact h.covered g .timer im (timerBlock pr) (timerFacts pr).2.2.2

end TimerPlacement
end Quic.DiscardSpace.Registered
