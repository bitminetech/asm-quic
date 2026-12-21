import Proofs.QuicFramesOutARM64AckRun

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.StreamAdvance.ARM64 (MemoryFrame)

variable {f : AckFrame.Interval} {rs : List AckFrame.Interval}

variable {t : Arm64.State} {z : AckImage a} {x : AckFrame.Input}

theorem ackBack (act : Active a s (callOffset .ack) 0) (e : Loaded l a) :
    let u := invoke a.b .ack s
    AtAck a u → AckEvidence a z u t x → Active a t 212 0 := by
  intro u h done
  have g := e.geometry
  have frame : Framed a t := h.frame.extend (Quic.StreamAdvance.ARM64.MemoryFrame.weaken
    done.frame (fun _ hit => g.ackWritable (r := a.b.entry+212) hit))
  obtain ⟨pc,sp,live,vec,keep,_⟩ := done.abi
  exact ⟨frame,pc,sp.trans act.sp,
    (keep 27 (by decide)).trans act.arena,
    (keep 23 (by decide)).trans act.packet,
    (keep 19 (by decide)).trans act.connection,
    (keep 21 (by decide)).trans act.cursor,
    (keep 22 (by decide)).trans act.limit,
    (keep 24 (by decide)).trans act.start,
    (keep 25 (by decide)).trans act.report,
    (keep 26 (by decide)).trans act.sprec,
    (keep 20 (by decide)).trans act.space,
    live,vec.trans act.vectors,(keep 18 (by decide)).trans act.platform⟩

end Quic.FramesOut.ARM64
