import Proofs.QuicOnLossTimerX86TidyFirst
import Proofs.QuicRingTidyX86
import Proofs.QuicDropSpaceRecordsX86Ambient
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}

open Quic.RingTidy.X86_64 (referenceMemory referenceHead referenceCount)

theorem TidyStart.stored (h : TidyStart a r n m s) (e : Loaded load a) (c : DetectSaved a s)
    (data : t.mem = referenceMemory s) :
    Framed a t ∧ Saved a (bytes t.mem) ∧ View a.b (bytes t.mem) (trimmedState a.b r n m) := by
  have lo := e.geometry.connWord (off := 2208) (by decide)
  have hi := e.geometry.connWord (off := 2216) (by decide)
  let head := BitVec.ofNat 64 (trimmed a.b r n m).1
  let count := BitVec.ofNat 64 (trimmed a.b r n m).2
  have bank := (c.bank.stateStore e lo head).stateStore e hi count
  have view := (h.view.written_both (a.b.connection + 2208) head).written_both (a.b.connection + 2216) count
  obtain ⟨hd,num⟩ := h.result e
  let u := {s with mem := s.mem.writeSize .q (a.b.connection + 2208) head}
  have first : u.mem = s.mem.writeSize .q (a.b.connection + 2208) head := rfl
  have second : t.mem = u.mem.writeSize .q (a.b.connection + 2216) count := by
    have ptr := h.metadata
    rw [data,referenceMemory,ptr,hd,num,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  obtain ⟨f1,w1⟩ := store_at e h.framed (.inl lo) first
  obtain ⟨fr,b⟩ := store_at e f1 (.inl hi) second
  rw [w1] at b
  refine ⟨fr,?_,?_⟩
  · rw [b];exact bank
  · rw [b];exact view

end Quic.OnLossTimer.X86_64
