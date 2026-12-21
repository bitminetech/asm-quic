import Proofs.QuicPacketBuildX86AtFrames
import Proofs.QuicFramesOutAccess

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile}

theorem AtFrames.entry (h : AtFrames a m xs gap s) (e : Loaded l a) (z : FramesImage a d) :
    FramesOut.X86_64.Loaded (a.calls (framesSite os.profile)) (framesGuest a d s) := by
  have g := e.geometry
  have geom := g.framesGeometry z.text h.room (framesLocation a)
  have origin : Views (a.initial.mem.readSize .q) (bytes a.initial.mem) := (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit)
  have actual : Views (s.mem.readSize .q) (bytes s.mem) := (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit)
  have fields := h.head.frameInputs (r := a.b.entry+511) (targets := d.targets) g origin actual e.fields
  rw [h.selected.cursor] at fields
  have loans := h.head.frameLoans (n := payloadStart a.b) (r := a.b.entry+511) (targets := d.targets)
    g origin actual e.ownership
  have ret := h.link
  rw [h.sp] at ret
  refine ⟨rfl,z.link,framesLocated e z,geom,h.pc,h.live,h.sp,ret,h.arena,h.request,h.packet,h.output,h.report,
    fields,loans,h.direction,h.linked d e,?_,z.executable,?_,?_,?_⟩
  · intro m eq
    constructor
    intro i hi
    have hit : (framesText os.profile a.b).Contains (a.b.child .frames + BitVec.ofNat 64 i) := by
      apply Quic.StreamOut.Registered.regionByte z.text.valid
      change i < (FramesOut.Registered.fetchImage os.profile).length
      cases os <;> exact hi
    exact (eq _ hit).trans ((h.frame _ (z.text.fixed _ hit).notWritable).trans (z.image i hi))
  · exact (e.executable _ (g.site (d := 511) (by rw [size os];decide))).2
  · exact fun v hv => e.readable v (g.framesReadable (offset := payloadStart a.b) (targets := d.targets) (r := a.b.entry+511) hv)
  · exact fun v hv => e.writable v (g.framesWritable (offset := payloadStart a.b) (targets := d.targets) (r := a.b.entry+511) hv)

end Quic.PacketBuild.X86_64
