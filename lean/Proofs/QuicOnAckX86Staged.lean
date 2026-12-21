import Proofs.QuicOnAckX86MaximumTests
import Proofs.QuicOnAckMark

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}


def stageSlots (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes)
    (flags : Address) : List (Nat × Address) :=
  (16,flags)::(24,k.ptr a.b)::(64,snapshot a.b m)::(0,q.delay)::saved a.initial

structure Staged (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (f : Address) (s : Cpu) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b u (bytes s.mem) (stageSlots a q k m f)
  ptr : s.regs.rax = (k.ptr a.b)
  high : s.regs.rcx = (largest a.b m)

theorem Comparing.stage {i : Nat} (h : Comparing a q k m s i) :
    Staged a q k m m 0 s i := by
  refine ⟨h.active,h.bank.select ?_,h.ptr,h.high⟩
  intro e mem
  simp only [stageSlots,frozen,List.mem_cons] at mem ⊢
  exact mem.elim (fun x => .inr (.inr (.inl x))) fun rest =>
    rest.elim Or.inl fun tail => tail.elim (fun x => .inr (.inl x)) fun z => .inr (.inr (.inr z))

end Quic.OnAck.X86_64
