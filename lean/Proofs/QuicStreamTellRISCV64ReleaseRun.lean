import Proofs.QuicStreamTellReleaseFacts
import Proofs.QuicStreamFreeRISCV64
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64ReleaseGrant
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

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

open Quic.StreamFree.Registered (operations publicKey Completed)

noncomputable def destructorTrace (key : StreamFree.Registered.Public) : ReleaseLog :=
  (operations key).flatMap (Quic.StreamFree.RISCV64.trace key)

structure Released (a : Invocation) (deps : Dependencies .linuxRV) (m : Bytes)
    (slots : List (Nat × Address)) (tx : List Nat) (xs : List Segment)
    (s t : RAMMachine) : Prop where
  result : Retired a.b (localBytes a.b m) (localBytes a.b (retired a.b m (bytes a t))) tx xs
  bank : Installed .linuxRV a.b (retired a.b m (bytes a t)) (bytes a t) slots
  pc : t.regs.get? .PC = some (continuation (a.calls (releaseSite .linuxRV)))
  regs : ∀ j, ¬ Quic.StreamFree.RISCV64.volatileReg j → s.regs.get? j = t.regs.get? j
  ram : ∀ i, a.footprint i → s.mem[i]? = t.mem[i]?
  retains : RetainsRAM s t

theorem AtRelease.run (k : AtRelease a m slots s) (e : Loaded l a) (z : ReleaseImage a deps)
    (ok : ReleaseReady a.b initial m start q state tx top) (rest : Children RAMMachine) :
    let es := destructorTrace (releaseKey .linuxRV a.b a.calls deps tx state.queue top)
    ∃ t, Route engine .linuxRV a.b (releaseChildren a deps rest)
      [.nested .release (.inl es)] s t ∧
      es.length ≤ destructorBudget a.b tx state.queue ∧ Released a deps m slots tx state.queue s t := by
  intro es
  obtain ⟨input,key⟩ := k.input e ok deps
  let c := destructor a deps s input
  let load := (a.calls (releaseSite .linuxRV))
  have ready := k.granted e z input
  obtain ⟨t,done,out,final⟩ := destructorTotal (Quic.StreamFree.RISCV64.refinement) (load := load) (a := c) ready
  have endRun : Completed (Quic.StreamFree.RISCV64.machine).model load c es t := by
    change Completed _ _ _ (destructorTrace (publicKey input)) _ at done
    rw [key] at done
    exact done
  have abi := endRun.abi
  have wit : releaseWitness a deps s t es :=
    ⟨c,rfl,rfl,rfl,rfl,rfl,ready,endRun.ran,endRun.calls⟩
  have args := k.args e deps
  have raw : StreamFree.Registered.Runs Quic.StreamFree.RISCV64.engine .linuxRV (releaseArgs .linuxRV a.b a.calls deps) s es t := by
    rw [← args]
    exact endRun.ran
  have guard : ∀ v : Address, StreamFree.Registered.untouched .linuxRV (releaseArgs .linuxRV a.b a.calls deps) v →
      (bytes a t) v.toNat = (bytes a s) v.toNat := by
    rw [← args]
    exact endRun.preserve
  have unique : ∀ u, releaseRun a deps s u → t = u := by
    rintro u ⟨ys,other⟩
    exact (StreamFree.Registered.Path.first_return (z.span.geometry e.geometry e.incoming.1 e.located e.link)
      Quic.StreamFree.RISCV64.deterministic raw.1 other.1 raw.2 other.2).2
  have bank := k.launched.bank.retired e.geometry guard
  have pc : t.regs.get? .PC = some (continuation (a.calls (releaseSite .linuxRV))) :=
    raw.2
  
  exact ⟨t,.call .release (Call.release.present _) (k.launched.pc)
    ⟨es,raw⟩ wit unique,destructorBound key endRun.bound,
    destructorResult (u := (bytes a t)) k.launched.bank e.geometry key endRun.result,
    bank.forget (fun _ hit => List.mem_cons_of_mem _ hit),pc,
    abi.2.1,abi.2.2.1,abi.2.2.2⟩

end Quic.StreamTell.RISCV64
