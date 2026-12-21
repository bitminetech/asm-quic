import Proofs.QuicStreamTellARM64CreditOutput
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

private theorem stageReadable (side : Quic.StreamCredit.ARM64.Side) (mem : Arm64.Memory)
    (b : Quic.StreamCredit.Buffers) (w : Address) (c : Quic.StreamCredit.Credit)
    (v : Address) (n : Nat) (h : mem.canRead v n = true) :
    (side.stageMemory mem b w c).canRead v n = true := by
  rw [Quic.StreamCredit.ARM64.Side.stageMemory]
  split
  · exact Quic.StreamCredit.ARM64.readable_write64 _ _ _ _ _
      (Quic.StreamCredit.ARM64.readable_write64 _ _ _ _ _ h)
  · exact h

private theorem creditReadable (p : Quic.StreamCredit.Public) (mem : Arm64.Memory)
    (v : Address) (n : Nat) (h : mem.canRead v n = true) :
    (Quic.StreamCredit.ARM64.finalMemory p mem).canRead v n = true := by
  apply stageReadable
  unfold Quic.StreamCredit.ARM64.streamMemory
  split
  · exact stageReadable _ _ _ _ _ _ _ h
  · exact h

theorem creditFrame {log : CreditLog} (e : Loaded l a) (k : AtCredit a m s)
    (w : creditWitness a s t log) (key : creditPublic a s = creditKey os.profile a.b a.calls q state)
    (done : Quic.StreamCredit.Completed (Quic.StreamCredit.ARM64.registered (creditOS os)) (creditLoad os (a.calls (creditSite os.profile))) s log t) :
    Framed a t := by
  apply k.launched.frame.extend
  refine ⟨?_,done.frame.1,?_⟩
  case refine_2 =>
    obtain ⟨u,run,_,_,mem,_⟩ := Quic.StreamCredit.ARM64.replay w.1
    obtain ⟨_,rfl⟩ := Quic.StreamCredit.ARM64.executes_deterministic w.2 run
    intro v n readable
    rw [mem]
    exact creditReadable _ _ _ _ readable
  intro v hv
  apply done.frame.2
  change ∀ r ∈ Quic.StreamCredit.mutableWords (creditPublic a s), ¬r.Contains v
  rw [key]
  intro r hit
  obtain ⟨addr,mem,rfl⟩ := List.mem_map.mp hit
  exact fun h => hv (.inl (submem (e.geometry.creditWrite mem).1 h))

end Quic.StreamTell.ARM64
