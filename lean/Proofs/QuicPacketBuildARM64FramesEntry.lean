import Proofs.QuicPacketBuildARM64AtFrames
import Proofs.QuicFramesOutAccess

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
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile}

open Quic.StreamAdvance.ARM64 (MemoryFrame)

theorem AtFrames.entry (h : AtFrames a m xs gap s) (e : Loaded l a) (z : FramesImage a d) :
    FramesOut.ARM64.Loaded (a.calls (framesSite os.profile)) (framesGuest a d s) := by
  have g := e.geometry
  have geom := g.framesGeometry z.text h.room (framesLocation a)
  have origin : Views a.initial.mem.read64 (bytes a.initial.mem) := (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)
  have actual : Views s.mem.read64 (bytes s.mem) := (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)
  have fields := h.head.frameInputs (r := a.b.entry+508) (targets := d.targets) g origin actual e.fields
  rw [h.selected.cursor] at fields
  have loans := h.head.frameLoans (n := payloadStart a.b) (r := a.b.entry+508) (targets := d.targets)
    g origin actual e.ownership
  refine ⟨rfl,z.link,framesLocated e z,geom,h.pc,h.live,h.sp,h.link,h.arena,h.request,h.packet,h.output,h.report,
    fields,loans,h.linked d e,?_,?_,?_,?_⟩
  · intro m eq perm
    have im := z.image m
      (fun v hit => (eq v hit).trans (MemoryFrame.outside h.frame v (z.text.fixed v hit).notWritable))
      (fun v => (perm v).trans (MemoryFrame.perm h.frame v))
    exact ⟨im.1,im.2⟩
  · exact fun v n hit => (MemoryFrame.executable h.frame _ _).trans (z.executable v n hit)
  · intro v n hit
    apply MemoryFrame.readable h.frame
    exact e.readable v n (g.framesReads (offset := payloadStart a.b) (r := a.b.entry+508) (targets := d.targets) hit)
  · exact fun v n hit => h.frame.write e v n
      (g.framesWrites (offset := payloadStart a.b) (r := a.b.entry+508) (targets := d.targets) hit)

end Quic.PacketBuild.ARM64
