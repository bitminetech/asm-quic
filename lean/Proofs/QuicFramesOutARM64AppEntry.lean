import Proofs.QuicFramesOutARM64AtApp
import Proofs.QuicAppFramesAccess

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

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}

open Quic.StreamAdvance.ARM64 (MemoryFrame)

theorem AtApp.entry (h : AtApp a m q s) (e : Loaded l a) (z : AppImage a d) :
    AppFrames.ARM64.Loaded (a.calls (appSite os.profile)) (appGuest a d q s) := by
  have g := e.geometry
  have geom := g.appGeometry z.text h.data.room h.data.within.count (appLocation a)
  have origin : Views a.initial.mem.read64 (bytes a.initial.mem) := (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)
  have actual : Views s.mem.read64 (bytes s.mem) := (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)
  have fields := h.bank.appInputs (r := a.b.entry+1020) (targets := d.targets)
    g h.data e.fields origin actual h.fixed h.unseen
  have loans := e.ownership.appTransfer (q := q) (r := a.b.entry+1020) (targets := d.targets)
    g origin actual (h.data.appStable g h.bank)
  refine ⟨rfl,z.link,appLocated e z,geom,h.pc,h.live,h.sp,h.link,h.arena,h.request,h.packet,h.output,h.report,
    fields,loans,h.linked d e,?_,?_,?_,?_⟩
  · intro m eq perm
    have im := z.image m
      (fun v hit => (eq v hit).trans (MemoryFrame.outside h.frame v (z.text.fixed v hit).notWritable))
      (fun v => (perm v).trans (MemoryFrame.perm h.frame v))
    exact ⟨im.1,im.2⟩
  · exact fun v n hit => (MemoryFrame.executable h.frame _ _).trans (z.executable v n hit)
  · intro v n hit
    apply MemoryFrame.readable h.frame
    exact e.readable v n (g.appReads (q := q) (r := a.b.entry+1020) (targets := d.targets) hit)
  · exact fun v n hit => h.frame.write e v n
      (g.appWrites (r := a.b.entry+1020) (targets := d.targets) h.data.room hit)

end Quic.FramesOut.ARM64
