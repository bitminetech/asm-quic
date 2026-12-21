import Expected.QuicStreamTellRISCV64CreditCall
import Proofs.QuicStreamTellCreditComplete
import Proofs.QuicStreamCreditRISCV64Equal
import Proofs.QuicStreamTellRISCV64Launch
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

structure AtCredit (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  launched : Launched a m (staged a) .credit s
  config : s.regs.get? .x10 = some (a.b.arena+16)
  connection : s.regs.get? .x11 = some (a.b.connection)
  stream : s.regs.get? .x12 = some (a.b.stream)

theorem creditUnique {u : RAMMachine} (one : creditRun a s t) (two : creditRun a s u) : t = u := by
  obtain ⟨es,h⟩ := one
  obtain ⟨fs,j⟩ := two
  exact congrArg Quic.StreamCredit.RISCV64.Guest.machine (Quic.StreamCredit.RISCV64.run_deterministic (a.calls (creditSite .linuxRV)) (creditGuest a s) es fs _ _ h j).2

theorem creditVerified :
    Quic.Baseline.Equal (Quic.StreamCredit.requirements Quic.StreamCredit.RISCV64.registered) :=
  Quic.StreamCredit.RISCV64.linux_equal

def creditPublic (a : Invocation) (s : RAMMachine) :=
  Quic.StreamCredit.RISCV64.registered.key (a.calls (creditSite .linuxRV)) (creditGuest a s)

structure CreditSeen (a : Invocation) (q : Request) (state : Quic.StreamTell.State)
    (log : CreditLog) : Prop where
  trace : ∃ s t, creditWitness a s t log ∧ creditPublic a s = creditKey .linuxRV a.b a.calls q state
  bound : log.length ≤ 43

theorem creditNested {log : CreditLog} (k : AtCredit a m s)
    (rest : Children RAMMachine) (w : creditWitness a s t log) :
    Route engine .linuxRV a.b (creditChildren a rest) [.nested .credit (.inl log)] s t := by
  have raw : creditRun a s t := ⟨log,w.2⟩
  exact .call .credit (Call.credit.present _) k.launched.pc raw w (fun _ h => creditUnique raw h)

theorem creditExec
    (entry : Quic.StreamCredit.RISCV64.registered.entry (a.calls (creditSite .linuxRV)) (creditGuest a s)) :
    ∃ log t, creditWitness a s t log ∧
      Quic.StreamCredit.Completed Quic.StreamCredit.RISCV64.registered (a.calls (creditSite .linuxRV)) (creditGuest a s) log {creditGuest a s with machine := t} := by
  have verified := creditVerified
  obtain ⟨log,t,ran⟩ := verified.terminationAndBounds.1 _ _ entry
  have done := creditComplete verified entry ran
  obtain ⟨⟨u,rfl,ex,pc⟩,outside⟩ := ran
  exact ⟨log,u,⟨entry,⟨u,rfl,ex,pc⟩,outside⟩,done⟩

end Quic.StreamTell.RISCV64
