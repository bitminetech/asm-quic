import Proofs.QuicPacketBuildRISCV64FramesEvidence
import Proofs.QuicPacketBuildFramePublic
import Proofs.QuicFramesOutRISCV64Paired

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {d : FrameMap .linuxRV} {other : Invocation} {r : Load .linuxRV} {es fs : FramesLog}

def streamSchedule (a : Invocation) := schedule a.b (fun v => mappedBytes (mapping a a.initial) v 8)

theorem FramesObserved.equal (e : Loaded l a) (e' : Loaded r other)
    (z : FramesImage a d) (z' : FramesImage other d)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (metadata : streamSchedule a = streamSchedule other)
    (headers : Headers a.b (bytes a a.initial) (bytes other other.initial) a.publicHeader)
    (left : FramesObserved a d es) (right : FramesObserved other d fs) : es = fs := by
  obtain ⟨v,xs,gap,s,t,h,img,done⟩ := left
  obtain ⟨w,ys,skip,u,y,j,img',done'⟩ := right
  refine FramesOut.RISCV64.pairedRuns (h.entry e z) (j.entry e' z') ?_ rfl pub ?_ ?_ ?_ done done'
  · change frameBuf .linuxRV a.b (payloadStart a.b) (a.b.entry+466) d.targets =
      frameBuf .linuxRV other.b (payloadStart other.b) (other.b.entry+466) d.targets
    rw [buf]
  · change schedule a.b (fun v => mappedBytes (mapping a s) v 8) = schedule other.b (fun v => mappedBytes (mapping other u) v 8)
    exact (h.head.scheduleEq e.geometry (prior := (fun v => mappedBytes (mapping a a.initial) v 8)) (fun _ fit => mappedWord fit rfl) (fun _ fit => mappedWord fit rfl)).trans
      (metadata.trans (j.head.scheduleEq e'.geometry (fun _ fit => mappedWord fit rfl) (fun _ fit => mappedWord fit rfl)).symm)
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

end Quic.PacketBuild.RISCV64
