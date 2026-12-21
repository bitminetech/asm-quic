import Proofs.QuicOnAckLinked
import Proofs.QuicOnAckLoan
import Proofs.QuicOnAckSampleLink
import Expected.QuicSetLossTimerRFCBaseline

namespace Quic.OnAck.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (codeRegions setup stackRegion stackDepth returnSlot Binding)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (readsImage submem subvalid)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}

def timerSite (pr : Profile) :=
  (Artifact.incoming (timerProfile pr))[2]'(by cases pr <;> decide)

structure TimerPlacement {pr : Profile} (d : Calls pr) where
  load : SetLossTimer.RFC9002.Registered.Load (timerProfile pr)
  site : load.site = timerSite pr
  slide : load.slide = (d (Call.timer.index pr)).slide

def timerBlock (pr : Profile) : Address × List UInt8 :=
  let site := timerSite pr
  let bytes := setup (timerProfile pr) site
  (Artifact.callPC (timerProfile pr) 0 site - BitVec.ofNat 64 bytes.length,
    bytes ++ site.call ++ site.continuation)

theorem timerFacts (pr : Profile) :
    (callSite (Call.timer.index pr)).entry = Artifact.entry (timerProfile pr) ∧
    (callSite (Call.timer.index pr)).edge.site = Artifact.callPC (timerProfile pr) 0 (timerSite pr) ∧
    BitVec.ofNat 64 pr.callLength = PTOPeriod.Linked.callLength (timerProfile pr) ∧
    included pr (timerBlock pr) = true := by
  cases pr <;> refine ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem TimerPlacement.base (u : TimerPlacement d) (placed : Located l d p) (bound : Resolved l d) :
    u.load.base = p.child .timer := by
  change _ = p.child Call.timer.kind
  rw [Call.timer.target placed,SetLossTimer.RFC9002.Registered.Load.base,u.slide,
    (d _).entryIdentity,(bound _).1,(timerFacts pr).1]

theorem TimerPlacement.call (u : TimerPlacement d) (bound : Resolved l d) :
    Artifact.callPC (timerProfile pr) u.load.slide u.load.site = (d (Call.timer.index pr)).actualCall := by
  rw [u.site,u.slide,(d _).callIdentity,(bound _).2.1,(timerFacts pr).2.1]
  unfold Artifact.callPC
  bv_omega

theorem TimerPlacement.returns (u : TimerPlacement d) (base : l.linkedEntry = (linkMap pr).entry)
    (placed : Located l d p) (bound : Resolved l d) :
    u.load.ret = p.entry + BitVec.ofNat 64 (Call.timer.next pr) := by
  rw [← Call.timer.afterCall base placed bound]
  unfold SetLossTimer.RFC9002.Registered.Load.ret Artifact.returnPC continuation
  rw [u.call bound,(timerFacts pr).2.2.1]

theorem TimerPlacement.caller (u : TimerPlacement d) (base : l.linkedEntry = (linkMap pr).entry)
    (placed : Located l d p) (bound : Resolved l d) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    let pc := Artifact.callPC (timerProfile pr) u.load.slide u.load.site -
      BitVec.ofNat 64 (setup (timerProfile pr) u.load.site).length
    let text := setup (timerProfile pr) u.load.site ++ u.load.site.call ++ u.load.site.continuation
    let r := Region.mk pc text.length
    r.Valid ∧ p.state.Disjoint r ∧ (p.scratch pr).Disjoint r ∧ readsImage read pc text := by
  have eq : Artifact.callPC (timerProfile pr) u.load.slide u.load.site -
      BitVec.ofNat 64 (setup (timerProfile pr) u.load.site).length =
      (timerBlock pr).1 + (d (Call.timer.index pr)).slide := by
    rw [u.site,u.slide]
    unfold timerBlock Artifact.callPC
    dsimp only
    bv_omega
  dsimp only
  rw [eq,u.site]
  exact covered g base placed bound .timer im _ (timerFacts pr).2.2.2

end Quic.OnAck.Registered
