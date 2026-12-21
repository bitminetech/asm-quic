import Proofs.QuicStreamTellCreditBytes
import Proofs.QuicStreamTellX86CreditGrant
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

theorem creditOutput {log : CreditLog} (g : Geometry os.profile a.b)
    (key : creditPublic a s = creditKey os.profile a.b a.calls q state)
    (done : Quic.StreamCredit.Completed (Quic.StreamCredit.X86_64.registered (creditOS os)) (creditLoad os (a.calls (creditSite os.profile))) s log t) :
    (bytes t.mem) = creditBytes a.b (bytes s.mem) (Quic.StreamCredit.reference q.windows state.credit) := by
  have out := done.agrees
  have frame := done.frame.2
  change Quic.StreamCredit.readState ((t.mem.readSize .q)) (creditPublic a s).buffers =
    Quic.StreamCredit.reference (creditPublic a s).windows (creditPublic a s).state at out
  rw [key] at out
  apply creditWritten (q := q) (s := state) (calls := a.calls) ((t.mem.readSize .q)) _ out
  · intro v away
    have same := frame v (by rw [show (Quic.StreamCredit.X86_64.registered (creditOS os)).key (creditLoad os (a.calls (creditSite os.profile))) s =
      creditKey os.profile a.b a.calls q state from key];exact away)
    simp only [Quic.HeapFree.X86_64.bytes,BitVec.isLt,ite_true,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact congrArg UInt8.ofBitVec same
  · intro i hi
    simp only [Quic.HeapFree.X86_64.bytes,if_neg (Nat.not_lt.mpr hi)]
  · intro v hit
    have fit : v.toNat+8 ≤ 2^64 := subvalid g.state (g.creditWrite hit).1
    exact Quic.TPWrite.X86_64.read_word _ _ fit

end Quic.StreamTell.X86_64
