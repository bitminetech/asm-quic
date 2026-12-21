import Proofs.QuicStreamTellCreditBytes
import Proofs.QuicStreamTellRISCV64CreditGrant
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

theorem creditOutput {log : CreditLog} (g : Geometry .linuxRV a.b)
    (key : creditPublic a s = creditKey .linuxRV a.b a.calls q state)
    (done : Quic.StreamCredit.Completed Quic.StreamCredit.RISCV64.registered (a.calls (creditSite .linuxRV)) (creditGuest a s) log {creditGuest a s with machine := t}) :
    (bytes a t) = creditBytes a.b (bytes a s) (Quic.StreamCredit.reference q.windows state.credit) := by
  have out := done.agrees
  have frame := done.frame.2
  change Quic.StreamCredit.readState (Quic.StreamCredit.RISCV64.word {creditGuest a s with machine := t}) (creditPublic a s).buffers =
    Quic.StreamCredit.reference (creditPublic a s).windows (creditPublic a s).state at out
  rw [key] at out
  apply creditWritten (q := q) (s := state) (calls := a.calls) (Quic.StreamCredit.RISCV64.word {creditGuest a s with machine := t}) _ out
  · intro v away
    have same := frame v (by rw [show Quic.StreamCredit.RISCV64.registered.key (a.calls (creditSite .linuxRV)) (creditGuest a s) =
      creditKey .linuxRV a.b a.calls q state from key];exact away)
    simp only [bytes,mappedBytesView,BitVec.isLt,ite_true,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact congrArg UInt8.ofBitVec same
  · intro i hi
    simp only [bytes,mappedBytesView,if_neg (Nat.not_lt.mpr hi)]
  · intro v hit
    have fit : v.toNat+8 ≤ 2^64 := subvalid g.state (g.creditWrite hit).1
    exact mappedWord (a := a) (s := t) fit rfl

end Quic.StreamTell.RISCV64
