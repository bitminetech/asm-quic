import Proofs.QuicPacketBuildARM64FramesEvidence

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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

variable {t : Arm64.State} {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile}

theorem framesBack (act : Active a s (callOffset .frames) a.b.cursor) (e : Loaded l a)
    (sprec : reg s 26 = a.b.sprec) :
    let u := invoke a.b .frames s
    AtFrames a m xs gap u → FramesEvidence a d u t → Active a t 508 a.b.cursor ∧ reg t 26 = a.b.sprec := by
  intro u h done
  have g := e.geometry
  have frame : Framed a t := h.frame.extend (Quic.StreamAdvance.ARM64.MemoryFrame.weaken
    done.frame (fun _ hit => g.framesWritable (offset := payloadStart a.b) (targets := d.targets) (r := a.b.entry+508) hit))
  obtain ⟨pc,sp,live,vec,keep,_⟩ := done.abi
  exact ⟨⟨frame,pc,sp.trans act.sp,
    (keep 27 (by decide)).trans act.arena,
    (keep 23 (by decide)).trans act.packet,
    (keep 19 (by decide)).trans act.connection,
    (keep 21 (by decide)).trans act.cursor,
    (keep 22 (by decide)).trans act.output,
    (keep 20 (by decide)).trans act.space,
    live,vec.trans act.vectors,(keep 18 (by decide)).trans act.platform⟩,(keep 26 (by decide)).trans sprec⟩

end Quic.PacketBuild.ARM64
