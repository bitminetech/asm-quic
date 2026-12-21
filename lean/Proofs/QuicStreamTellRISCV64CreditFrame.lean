import Proofs.QuicStreamTellRISCV64CreditOutput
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

open Quic.StreamCredit.RISCV64 (Guest Side patch streamMemory finalMemory)

private theorem patchResident (d : Guest) (s : RAMMachine) (v w : Address) :
    RetainsRAM s (patch d s v w) :=
  RetainsRAM.patchList s (d.physicalAt v) (List.range 8) (fun i => (w >>> (8 * i)).setWidth 8)

private theorem stageResident (d : Guest) (s : RAMMachine) (side : Side) :
    RetainsRAM s (side.stageMemory d s) := by
  rw [Quic.StreamCredit.RISCV64.Side.stageMemory]
  split
  · exact RetainsRAM.trans (patchResident d s (side.maxAddress d.buffers) (Quic.StreamCredit.candidate (side.window d) (side.credit d))) (patchResident d _ _ _)
  · exact .refl _

private theorem guestRetains (l : Load .linuxRV) (d : Guest) :
    RetainsRAM d.machine (finalMemory l d) := by
  have h : RetainsRAM d.machine (streamMemory l d) := by
    unfold streamMemory
    split
    · exact stageResident d d.machine .stream
    · exact .refl _
  exact h.trans (stageResident d (streamMemory l d) .connection)

theorem creditFrame {log : CreditLog} (w : creditWitness a s t log)
    (done : Quic.StreamCredit.Completed Quic.StreamCredit.RISCV64.registered (a.calls (creditSite .linuxRV)) (creditGuest a s) log {creditGuest a s with machine := t}) :
    ResidentFrame a.footprint s t := by
  obtain ⟨u,run,_⟩ := Quic.StreamCredit.RISCV64.canonical_execution w.1
  obtain ⟨eq,_⟩ := Quic.StreamCredit.RISCV64.run_deterministic _ _ _ _ _ _ w.2 run
  subst log
  obtain ⟨m,exec,pc,mem,_⟩ := Quic.StreamCredit.RISCV64.replay w.1
  obtain ⟨⟨n,ne,ex,ret⟩,away⟩ := w.2
  have et : t = n := congrArg Guest.machine ne
  obtain ⟨_,em⟩ := Quic.StreamCredit.RISCV64.execute_deterministic ex exec ret pc away away
  refine ⟨done.frame.1.1,done.frame.1.2,?_⟩
  subst t
  rw [em]
  have same := guestRetains (a.calls (creditSite .linuxRV)) (creditGuest a s)
  intro i hi
  rw [mem]
  exact same i hi

end Quic.StreamTell.RISCV64
