import Expected.QuicOnAckTimerStack
import Proofs.QuicOnAckTimerLink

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

variable {v : Address}

theorem timer_outside (u : TimerPlacement d) :
    Outside u.load.base u.load.space u.load.period u.load.ret := by
  let r := timerProfile pr
  let off := BitVec.ofInt 64 (timerSite pr).offset + PTOPeriod.Linked.callLength r
  have ret : u.load.ret = u.load.base + off := by
    unfold SetLossTimer.RFC9002.Registered.Load.ret Artifact.returnPC Artifact.callPC
      SetLossTimer.RFC9002.Registered.Load.base off r
    rw [u.site,BitVec.add_assoc]
  have diff (x y z : Address) : x + y - (x + z) = y - z := by bv_omega
  have sub (x y : Address) : x + y - x = y := by bv_omega
  unfold Outside SetLossTimer.RFC9002.Registered.Load.space SetLossTimer.RFC9002.Registered.Load.period
  rw [ret,sub,diff,diff]
  unfold off r
  cases pr <;> decide +kernel

end Quic.OnAck.Registered
