import Proofs.QuicFramesOutX86ResumeCopy
import Proofs.QuicFramesOutCryptoPlan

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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


def payloadTestLog (p : Profile) (b : Buffers) :=
  (payloadArgsLog p b) ++ chooseCopyLog p b

theorem payloadTest (e : Loaded l a) (before : BeforePayload a s q) :
    ∃ t, Path engine os.profile a.b (payloadTestLog os.profile a.b) s t ∧
      Pointers a t (if copyAligned a.b q (payloadStart a.b q) then 898 else 949) q := by
  obtain ⟨u,first,args⟩ := payloadArgs e before
  obtain ⟨t,check,out⟩ := chooseCopy e args
  exact ⟨t,first.append check,out⟩

theorem payloadTestScope (e : Loaded l a) : Scoped os.profile a.b (payloadTestLog os.profile a.b) :=
  (payloadArgsScope e).append (chooseCopyScope e)

noncomputable def fastTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :=
  ((spillLog os.profile a.b).map Observation.step ++ alignedTrace α a q) ++
    (resumeCopyLog os.profile a.b).map Observation.step

theorem fastCopy (e : Loaded l a) (z : CopyImage a) (rest : Children Cpu)
    (before : Pointers a s 898 q) (go : emitCrypto a.b q = true)
    (ok : copyAligned a.b q (payloadStart a.b q)) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest) (fastTrace rest.Log a q) s t ∧
      PayloadDone a t q ∧
      (copyEvents a q (payloadStart a.b q)).length ≤ 7 * sendCount a.b q + 9 := by
  obtain ⟨u,step,args⟩ := spill e before
  obtain ⟨v,run,out,len⟩ := throughCopyCall e z rest args go ok
  obtain ⟨t,last,done⟩ := resumeCopy e out
  exact ⟨t,.append (.append (.block step (spillScope e)) run)
    (.block last (resumeCopyScope e)),done,len⟩

theorem fastTraceEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation os}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) :
    fastTrace α a q = fastTrace α other q' := by
  unfold fastTrace alignedTrace copyEvents payload payloadStart offsetEnd sourceAt
  rw [buf,calls,same.app.length,same.sent,sendCountSame same]

theorem fastCost {α : Type} (charge : α → Nat) (a : Invocation os) (q : Quic.FramesOut.State)
    (bound : (copyEvents a q (payloadStart a.b q)).length ≤ 7 * sendCount a.b q + 9) :
    cost (copyCharge charge) (fastTrace α a q) ≤ 7 * sendCount a.b q + 17 := by
  have setup : (spillLog os.profile a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have finish : (resumeCopyLog os.profile a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have run : cost (copyCharge charge) (alignedTrace α a q) =
      1 + (copyEvents a q (payloadStart a.b q)).length := by
    simp [alignedTrace,cost,copyCharge]
  simp only [fastTrace,costAppend,costSteps]
  omega

end Quic.FramesOut.X86_64
