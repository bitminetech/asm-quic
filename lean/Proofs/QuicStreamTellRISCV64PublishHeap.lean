import Proofs.QuicStreamTellRISCV64HeapRun
import Proofs.QuicStreamTellRISCV64HeapUnique
import Proofs.QuicHeapFreeRISCV64
import Proofs.QuicStreamTellHeapFacts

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
open Quic.TPRead.Registered (readsImage)

variable {off : Nat} {h : Heap (localBytes a.b m) a.b.extent} {block : Block}

open Quic.Baseline (Equal)
variable {es : HeapLog}

theorem heapBack (e : Loaded l a) (act : Active l a s (callOffset .releaseBlock)) :
    let u := callStep l.actualEntry (callOffset .releaseBlock) (a.b.child .heapFree) s
    AtHeap a m slots off u → HeapDone a m slots h off u t es →
      Active l a t (callOffset .releaseBlock + 4) := by
  intro u k done
  have pc := done.witness.1.2.2
  have link : resume a.b .releaseBlock = continuation (a.calls (heapSite .linuxRV)) := resume_eq e _
  rw [← link] at pc
  have f := k.launched.frame
  have frame : CallFrame a t := by
    refine ⟨fun r hr => (f.regs r hr).trans (done.frame.1 r fun bad => hr (.inl (.inl bad))),
      fun i hi => (f.ram i hi).trans (done.frame.2 i hi),
      fun i hi => done.frame.retains i (f.retains i hi),?_⟩
    intro r mem first
    have present := f.present r mem first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [← done.frame.1 _ (by simp [ScratchRegister])] <;> exact present
  rw [resume,e.located.entry] at pc
  have keep {n : Nat} {v : Address} (h : HasWord s n v) (ok : ¬ ScratchRegister (xreg n))
      (diff : xreg n ≠ xreg 1) : HasWord t n v := by
    have before : HasWord u n v := h.callKeep diff
    unfold HasWord at *
    rw [← done.frame.1 _ ok]
    exact before
  exact ⟨⟨pc,frame⟩,keep act.sp (by simp [xreg,ScratchRegister]) (by decide),
    keep act.arena (by simp [xreg,ScratchRegister]) (by decide),
    keep act.actions (by simp [xreg,ScratchRegister]) (by decide),
    keep act.stream (by simp [xreg,ScratchRegister]) (by decide),
    keep act.connection (by simp [xreg,ScratchRegister]) (by decide),
    keep act.freed (by simp [xreg,ScratchRegister]) (by decide)⟩

def freeSlots (a : Invocation) (off : Nat) :=
  (releaseSlot .linuxRV,BitVec.ofNat 64 off)::staged a

def heapLog (a : Invocation) (rest : Children RAMMachine) (es : HeapLog) :
    List (Observation (heapChildren a rest).Log) :=
  [.step (callEvent a.b .releaseBlock),.nested .heapFree (.inl es)]

theorem publishHeap (e : Loaded l a) (z : HeapImage a) (rest : Children RAMMachine)
    (act : Active l a s (callOffset .releaseBlock))
    (bank : Installed .linuxRV a.b m (bytes a s) (freeSlots a off))
    (arena : HasWord s 10 a.b.arena)
    (arg : HasWord s 11 (cell .linuxRV a.b (releaseSlot .linuxRV)))
    (small : off < 2^64) (pick : allocatedBlock h off = some block) :
    ∃ es t, Route engine .linuxRV a.b (heapChildren a rest) (heapLog a rest es) s t ∧
      Active l a t (callOffset .releaseBlock + 4) ∧
      Installed .linuxRV a.b (freedMemory a.b h off) (bytes a t) (staged a) ∧
      HeapSeen (Quic.HeapFree.RISCV64.registered) (heapKey .linuxRV a.b a.calls h off) es ∧ es.length ≤ 2400 := by
  obtain ⟨path,launched⟩ := launch .releaseBlock e act bank z.aligned
  let u := callStep l.actualEntry (callOffset .releaseBlock) (a.b.child .heapFree) s
  have k : AtHeap a m (freeSlots a off) off u :=
    ⟨launched,arena.callKeep (by decide),arg.callKeep (by decide),List.mem_cons_self,small⟩
  obtain ⟨es,t,run,done⟩ := k.run e z pick rest
  exact ⟨es,t,(Route.block path (callScope e .releaseBlock)).append run,heapBack e act k done,
    done.bank.forget (fun _ hit => List.mem_cons_of_mem _ hit),done.seen,done.bound⟩

end Quic.StreamTell.RISCV64
