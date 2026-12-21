import Proofs.QuicFramesOutAppShared
import Proofs.QuicFramesOutX86AppInvoke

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


theorem AtApp.headers (h : AtApp a m q s) (e : Loaded l a) :
    Headers a.b (bytes s.mem) (bytes a.initial.mem) a.publicHeader :=
  h.data.stagedHeaders e.geometry h.bank (e.ownership.original e.geometry (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit))

variable {other : Invocation os} {r : Load os.profile} {q' : Quic.FramesOut.State} {xs ys : AppLog}

theorem AppObserved.equal (e : Loaded l a) (e' : Loaded r other) (z : AppImage a d)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (headers : Headers a.b (bytes a.initial.mem) (bytes other.initial.mem) a.publicHeader)
    (same : Same q q') (left : AppObserved a d q xs) (right : AppObserved other d q' ys) :
    xs = ys := by
  obtain ⟨m,s,t,h,img,tx,done,rfl⟩ := left
  obtain ⟨m',s',t',h',img',ty,done',rfl⟩ := right
  refine AppFrames.X86_64.pairedRuns (h.entry e z) ?_ rfl pub ?_ ?_ done done'
  · change appBuf os.profile a.b q (a.b.entry+1112) d.targets =
      appBuf os.profile other.b q' (other.b.entry+1112) d.targets
    rw [buf]
    exact sameBuffers same _ _
  · intro i hi
    have one := h.data.stagedPacket e.geometry h.bank i hi
    have two := h'.data.stagedPacket e'.geometry h'.bank i hi
    rw [← buf] at two
    exact one.trans ((same.app.packet i hi).trans two.symm)
  · intro i live fit
    have two := h'.headers e'
    rw [← buf,← pub] at two
    exact (h.headers e i live fit).trans ((headers i live fit).trans (two i live fit).symm)

end Quic.FramesOut.X86_64
