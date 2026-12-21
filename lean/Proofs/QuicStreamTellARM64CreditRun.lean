import Expected.QuicStreamTellARM64CreditCall
import Proofs.QuicStreamTellCreditComplete
import Proofs.QuicStreamCreditARM64Equal
import Proofs.QuicStreamTellARM64Launch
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

structure AtCredit (a : Invocation os) (m : Bytes) (s : Arm64.State) : Prop where
  launched : Launched a m (staged a) .credit s
  config : reg s 0 = a.b.arena+16
  connection : reg s 1 = a.b.connection
  stream : reg s 2 = a.b.stream

theorem creditUnique {u : Arm64.State} (one : creditRun a s t) (two : creditRun a s u) : t = u := by
  obtain ⟨es,h⟩ := one
  obtain ⟨fs,j⟩ := two
  exact (Quic.StreamCredit.ARM64.executes_deterministic h j).2

theorem creditVerified (os : OS) :
    Quic.Baseline.Equal (Quic.StreamCredit.requirements (Quic.StreamCredit.ARM64.registered (creditOS os))) :=
  (Quic.StreamCredit.ARM64.arm64_equal (creditOS os))

def creditPublic (a : Invocation os) (s : Arm64.State) :=
  (Quic.StreamCredit.ARM64.registered (creditOS os)).key (creditLoad os (a.calls (creditSite os.profile))) s

structure CreditSeen (a : Invocation os) (q : Request) (state : Quic.StreamTell.State)
    (log : CreditLog) : Prop where
  trace : ∃ s t, creditWitness a s t log ∧ creditPublic a s = creditKey os.profile a.b a.calls q state
  bound : log.length ≤ 43

theorem creditNested {log : CreditLog} (k : AtCredit a m s)
    (rest : Children Arm64.State) (w : creditWitness a s t log) :
    Route engine os.profile a.b (creditChildren a rest) [.nested .credit (.inl log)] s t := by
  have raw : creditRun a s t := ⟨log,w.2⟩
  exact .call .credit (Call.credit.present _) (congrArg some k.launched.pc) raw w (fun _ h => creditUnique raw h)

theorem creditExec
    (entry : (Quic.StreamCredit.ARM64.registered (creditOS os)).entry (creditLoad os (a.calls (creditSite os.profile))) s) :
    ∃ log t, creditWitness a s t log ∧
      Quic.StreamCredit.Completed (Quic.StreamCredit.ARM64.registered (creditOS os)) (creditLoad os (a.calls (creditSite os.profile))) s log t := by
  have verified := creditVerified os
  obtain ⟨log,t,ran⟩ := verified.terminationAndBounds.1 _ _ entry
  have done := creditComplete verified entry ran
  exact ⟨log,t,⟨entry,ran⟩,done⟩

end Quic.StreamTell.ARM64
