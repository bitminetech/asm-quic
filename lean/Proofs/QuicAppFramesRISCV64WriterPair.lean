import Proofs.QuicAppFramesRISCV64WriterReturn
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap .linuxRV} {d : Invocation} {q' : Quic.AppFrames.State}

theorem WriterObserved.paired {x y : WriterLog} {src : StreamOut.Source} {flags : UInt64}
    {ls : StreamOut.Losses} {v w : StreamOut.QueueView}
    (left : WriterObserved a layout ring q ⟨src,v,flags,ls⟩ x)
    (right : WriterObserved d layout ring q' ⟨src,w,flags,ls⟩ y)
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (pub : a.publicHeader = d.publicHeader)
    (states : Same q q')
    (agree : Headers a.b (bytes a a.initial) (bytes d d.initial) a.publicHeader) :
    x = y := by
  obtain ⟨s₁,t₁,es₁,img₁,done₁,held₁,packet₁,rfl⟩ := left
  obtain ⟨s₂,t₂,es₂,img₂,done₂,held₂,packet₂,rfl⟩ := right
  rw [← buffers,← pub] at held₂
  rw [← buffers] at packet₂
  let u := writerGuest a layout q ⟨src,v,flags,ls⟩ s₁
  let r := writerGuest d layout q' ⟨src,w,flags,ls⟩ s₂
  have args : u.b = r.b := by
    change writer a.b a.calls layout q ⟨src,v,flags,ls⟩ = writer d.b d.calls layout q' ⟨src,w,flags,ls⟩
    rw [← buffers,← calls]
    exact sameWriter states
  have same : StreamOut.RISCV64.WriterAgreement u r layout.lower := by
    refine ⟨args,rfl,pub,?_⟩
    intro st transfer i live
    have hi : a.publicHeader i := live.1
    have fit : StreamRead.headerFits a.b.q.arena i := live.2
    change StreamRead.metadata (wordAt (bytes a s₁)) a.b.arena i =
      StreamRead.metadata (wordAt (bytes d s₂)) a.b.arena i
    exact (held₁ i hi fit).trans ((agree i hi fit).trans (held₂ i hi fit).symm)
  exact StreamOut.RISCV64.pairedRuns same
    (fun i hi => (packet₁ i hi).trans ((states.packet i hi).trans (packet₂ i hi).symm)) done₁ done₂

end Quic.AppFrames.RISCV64
