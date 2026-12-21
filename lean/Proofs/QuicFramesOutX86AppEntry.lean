import Proofs.QuicFramesOutX86AtApp
import Proofs.QuicAppFramesAccess

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}

theorem AtApp.entry (h : AtApp a m q s) (e : Loaded l a) (z : AppImage a d) :
    AppFrames.X86_64.Loaded (a.calls (appSite os.profile)) (appGuest a d q s) := by
  have g := e.geometry
  have geom := g.appGeometry z.text h.data.room h.data.within.count (appLocation a)
  have origin : Views (a.initial.mem.readSize .q) (bytes a.initial.mem) := (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit)
  have actual : Views (s.mem.readSize .q) (bytes s.mem) := (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit)
  have fields := h.bank.appInputs (r := a.b.entry+1112) (targets := d.targets)
    g h.data e.fields origin actual h.fixed h.unseen
  have loans := e.ownership.appTransfer (q := q) (r := a.b.entry+1112) (targets := d.targets)
    g origin actual (h.data.appStable g h.bank)
  have ret := h.link
  rw [h.sp] at ret
  refine ⟨rfl,z.link,appLocated e z,geom,h.pc,h.live,h.sp,ret,h.arena,h.request,h.packet,h.output,h.report,
    fields,loans,h.direction,h.linked d e,?_,z.executable,?_,?_,?_⟩
  · intro m eq
    constructor
    intro i hi
    have hit : (appText os.profile a.b).Contains (a.b.child .application + BitVec.ofNat 64 i) := by
      apply Quic.StreamOut.Registered.regionByte z.text.valid
      change i < (AppFrames.Registered.fetchImage os.profile).length
      cases os <;> exact hi
    exact (eq _ hit).trans ((h.frame _ (z.text.fixed _ hit).notWritable).trans (z.image i hi))
  · exact (e.executable _ (g.site (d := 1112) (by rw [size os];decide))).2
  · exact fun v hv => e.readable v (g.appReadable (q := q) (targets := d.targets) (r := a.b.entry+1112) hv)
  · exact fun v hv => e.writable v (g.appWritable (targets := d.targets) (r := a.b.entry+1112) h.data.room hv)

end Quic.FramesOut.X86_64
