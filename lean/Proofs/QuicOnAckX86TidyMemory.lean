import Proofs.QuicRingTidyX86
import Proofs.QuicOnAckX86TidyFirst
import Expected.QuicOnAckX86TidyEnv

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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

open Quic.TPWrite.X86_64 (read_word)
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

open Quic.RingTidy.X86_64 (referenceMemory referenceHead referenceCount)

theorem TidyStart.stored (h : TidyStart a r n m slots s) (e : Loaded l a)
    (data : t.mem = referenceMemory s) :
    Framed a t ∧ Installed os.profile a.b (trimmedState a.b r n m) (bytes t.mem) slots := by
  have lo := e.geometry.connHit (d := 2208) (n := 8) (by decide) (by decide)
  have hi := e.geometry.connHit (d := 2216) (n := 8) (by decide) (by decide)
  let head := BitVec.ofNat 64 (trimmed a.b r n m).1
  let count := BitVec.ofNat 64 (trimmed a.b r n m).2
  obtain ⟨hd,num⟩ := h.result e
  let u := {s with mem := s.mem.writeSize .q (a.b.connection + 2208) head}
  have first : u.mem = s.mem.writeSize .q (a.b.connection + 2208) head := rfl
  have second : t.mem = u.mem.writeSize .q (a.b.connection + 2216) count := by
    have ptr := h.metadata
    rw [data,referenceMemory,ptr,hd,num,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  obtain ⟨f1,w1⟩ := store_at e h.frame (.inl lo) first
  obtain ⟨fr,b⟩ := store_at e f1 (.inl hi) second
  rw [w1] at b
  refine ⟨fr,?_⟩
  exact (h.bank.update e.geometry (w := head) lo rfl).update e.geometry (w := count) hi b

end Quic.OnAck.X86_64
