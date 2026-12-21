import Proofs.QuicPacketBuildARM64FramesEvidence
import Proofs.QuicPacketBuildFramePublic
import Proofs.QuicFramesOutARM64Paired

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

open Quic.AppFrames.Registered (Views)
variable {d : FrameMap os.profile} {other : Invocation os} {r : Load os.profile} {es fs : FramesLog}

def streamSchedule (a : Invocation os) := schedule a.b a.initial.mem.read64

theorem FramesObserved.equal (e : Loaded l a) (e' : Loaded r other)
    (z : FramesImage a d) (z' : FramesImage other d)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (metadata : streamSchedule a = streamSchedule other)
    (headers : Headers a.b (bytes a.initial.mem) (bytes other.initial.mem) a.publicHeader)
    (left : FramesObserved a d es) (right : FramesObserved other d fs) : es = fs := by
  obtain ⟨v,xs,gap,s,t,h,img,done⟩ := left
  obtain ⟨w,ys,skip,u,y,j,img',done'⟩ := right
  refine FramesOut.ARM64.pairedRuns (h.entry e z) (j.entry e' z') ?_ rfl pub ?_ ?_ ?_ done done'
  · change frameBuf os.profile a.b (payloadStart a.b) (a.b.entry+508) d.targets =
      frameBuf os.profile other.b (payloadStart other.b) (other.b.entry+508) d.targets
    rw [buf]
  · change schedule a.b s.mem.read64 = schedule other.b u.mem.read64
    exact (h.head.scheduleEq e.geometry (prior := a.initial.mem.read64) (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit) (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)).trans
      (metadata.trans (j.head.scheduleEq e'.geometry (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit) (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)).symm)
  · intro i hi
    have one := h.head.publicPacket e.geometry h.selected i hi
    have two := j.head.publicPacket e'.geometry j.selected i hi
    rw [← buf] at two
    exact one.trans two.symm
  · intro i live fit
    have one := h.head.headers (header := a.publicHeader) e.geometry
    have two := j.head.headers (header := other.publicHeader) e'.geometry
    rw [← buf,← pub] at two
    exact (one i live fit).trans ((headers i live fit).trans (two i live fit).symm)

end Quic.PacketBuild.ARM64
