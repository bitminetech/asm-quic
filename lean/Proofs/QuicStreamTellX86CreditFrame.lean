import Proofs.QuicStreamTellX86CreditOutput
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem creditFrame {log : CreditLog} (e : Loaded l a) (k : AtCredit a m s)
    (key : creditPublic a s = creditKey os.profile a.b a.calls q state)
    (done : Quic.StreamCredit.Completed (Quic.StreamCredit.X86_64.registered (creditOS os)) (creditLoad os (a.calls (creditSite os.profile))) s log t) :
    Framed a t := by
  apply k.launched.frame.extend
  intro v hv
  apply done.frame.2
  change ∀ r ∈ Quic.StreamCredit.mutableWords (creditPublic a s), ¬r.Contains v
  rw [key]
  intro r hit
  obtain ⟨addr,mem,rfl⟩ := List.mem_map.mp hit
  exact fun h => hv (.inl (submem (e.geometry.creditWrite mem).1 h))

end Quic.StreamTell.X86_64
