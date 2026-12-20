import Proofs.QuicAppFramesRISCV64Traversal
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

theorem Walk.paired {xs : List Slot} {es fs : List (Observation StreamLog)}
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (pub : a.publicHeader = d.publicHeader)
    (loans : Loans a.b (wordAt (bytes a a.initial)) a.publicHeader a.payloadLoan)
    (agree : Headers a.b (bytes a a.initial) (bytes d d.initial) a.publicHeader)
    (sub : ∀ y ∈ xs, y ∈ a.b.slots)
    (states : Same q q')
    (left : Walk a layout ring xs q es) (right : Walk d layout ring xs q' fs) :
    es = fs := by
  induction xs generalizing q q' es fs with
  | nil =>
    rw [Walk] at left right
    rw [left,right,buffers]
  | cons x xs ih =>
    have hx := sub x List.mem_cons_self
    have rest := fun y hy => sub y (List.mem_cons_of_mem x hy)
    cases x with
    | unassigned i =>
      rw [Walk] at left right
      obtain ⟨u,rfl,h1⟩ := left
      obtain ⟨v,rfl,h2⟩ := right
      rw [ih rest states h1 h2,buffers,calls]
    | assigned src f ls =>
      rw [Walk] at left right
      obtain ⟨log,u,rfl,obs,h1⟩ := left
      obtain ⟨log',v,rfl,obs',h2⟩ := right
      have same := WriterObserved.paired obs obs' buffers calls pub states agree
      have after := pairedVisit loans agree hx states
      rw [← buffers] at h2
      have tail := ih rest after h1 h2
      rw [tail,same,buffers,calls]

end Quic.AppFrames.RISCV64
