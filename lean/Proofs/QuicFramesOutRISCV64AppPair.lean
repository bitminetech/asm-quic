import Proofs.QuicFramesOutAppShared
import Proofs.QuicFramesOutRISCV64AppInvoke

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}


theorem AtApp.headers (h : AtApp a m q s) (e : Loaded l a) :
    Headers a.b (bytes a s) (bytes a a.initial) a.publicHeader :=
  h.data.stagedHeaders e.geometry h.bank (e.ownership.original e.geometry (fun _ fit => mappedWord fit rfl))

variable {other : Invocation} {r : Load .linuxRV} {q' : Quic.FramesOut.State} {xs ys : AppLog}

theorem AppObserved.equal (e : Loaded l a) (e' : Loaded r other) (z : AppImage a d)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (headers : Headers a.b (bytes a a.initial) (bytes other other.initial) a.publicHeader)
    (same : Same q q') (left : AppObserved a d q xs) (right : AppObserved other d q' ys) :
    xs = ys := by
  obtain ⟨m,s,t,h,img,tx,done,rfl⟩ := left
  obtain ⟨m',s',t',h',img',ty,done',rfl⟩ := right
  refine AppFrames.RISCV64.pairedRuns (h.entry e z) ?_ rfl pub ?_ ?_ done done'
  · change appBuf .linuxRV a.b q (a.b.entry+850) d.targets =
      appBuf .linuxRV other.b q' (other.b.entry+850) d.targets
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

end Quic.FramesOut.RISCV64
