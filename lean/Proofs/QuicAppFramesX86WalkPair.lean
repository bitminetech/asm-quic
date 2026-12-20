import Proofs.QuicAppFramesX86Traversal
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap os.profile} {d : Invocation os} {q' : Quic.AppFrames.State}

theorem Walk.paired {xs : List Slot} {es fs : List (Observation StreamLog)}
    (buffers : a.b = d.b) (calls : a.calls = d.calls) (pub : a.publicHeader = d.publicHeader)
    (loans : Loans a.b (wordAt (bytes a.initial.mem)) a.publicHeader a.payloadLoan)
    (agree : Headers a.b (bytes a.initial.mem) (bytes d.initial.mem) a.publicHeader)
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

end Quic.AppFrames.X86_64
