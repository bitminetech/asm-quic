import Proofs.QuicRecordSentSpaceField
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}


open Quic.StreamFree.Registered (submem)


open Quic.Put24.Contract (Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (setup stackRegion stackDepth returnSlot codeRegions)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Load p} {c : Calls p}


def timerSite (p : Profile) := (Artifact.incoming (timerProfile p))[1]'(by cases p <;> decide +kernel)

theorem timerSelected (r : Resolved l c) : c.timer.site = timerSite p := by
  have all : (Artifact.incoming (timerProfile p)).all (fun s =>
      s.symbol != "quic_record_sent" || decide (s = timerSite p)) = true := by
    cases p <;> decide +kernel
  simpa [r.caller] using List.all_eq_true.mp all c.timer.site c.timer.selected

def timerOff : Profile → Nat
  | .linuxRV => 224
  | .linuxX86 | .windowsX86 | .macosX86 => 248
  | _ => 220

theorem timerInside (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry)
    (g : Geometry p b) :
    inside (b.code p) (Artifact.callPC (timerProfile p) c.timer.slide c.timer.site -
      BitVec.ofNat 64 (setup (timerProfile p) c.timer.site).length)
      (setup (timerProfile p) c.timer.site ++ c.timer.site.call ++ c.timer.site.continuation).length := by
  have h : Artifact.callPC (timerProfile p) 0 (timerSite p) -
      BitVec.ofNat 64 (setup (timerProfile p) (timerSite p)).length =
      (linkMap p).entry + BitVec.ofNat 64 (timerOff p) := by cases p <;> decide +kernel
  have eq : Artifact.callPC (timerProfile p) c.timer.slide (timerSite p) -
      BitVec.ofNat 64 (setup (timerProfile p) (timerSite p)).length =
      b.entry + BitVec.ofNat 64 (timerOff p) := by
    rw [e.entry,l.entryIdentity,link,r.slide]
    unfold Artifact.callPC at *
    bv_omega
  rw [timerSelected r,eq]
  exact inside_offset g.code (d := timerOff p)
    (by simp only [Buffers.code]; cases p <;> decide +kernel) (by cases p <;> decide +kernel)

theorem timer_outside (u : Resolved l c) :
    Outside c.timer.base c.timer.space c.timer.period c.timer.ret := by
  let r := timerProfile p
  let off := BitVec.ofInt 64 (timerSite p).offset + PTOPeriod.Linked.callLength r
  have ret : c.timer.ret = c.timer.base + off := by
    unfold SetLossTimer.RFC9002.Registered.Load.ret Artifact.returnPC Artifact.callPC
      SetLossTimer.RFC9002.Registered.Load.base off r
    rw [timerSelected u,BitVec.add_assoc]
  have diff (x y z : Address) : x + y - (x + z) = y - z := by bv_omega
  have sub (x y : Address) : x + y - x = y := by bv_omega
  unfold Outside SetLossTimer.RFC9002.Registered.Load.space SetLossTimer.RFC9002.Registered.Load.period
  rw [ret,sub,diff,diff]
  unfold off r
  cases p <;> decide +kernel

end Quic.RecordSent.Registered
