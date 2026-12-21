import Proofs.QuicStreamTellRISCV64Partial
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

structure AtHeap (a : Invocation) (m : Bytes) (slots : List (Nat × Address))
    (off : Nat) (s : RAMMachine) : Prop where
  launched : Launched a m slots .releaseBlock s
  arena : s.regs.get? .x10 = some a.b.arena
  arg : s.regs.get? .x11 = some (cell .linuxRV a.b (releaseSlot .linuxRV))
  value : (releaseSlot .linuxRV,BitVec.ofNat 64 off) ∈ slots
  small : off < 2^64

namespace AtHeap

variable (k : AtHeap a m slots off s) (e : Loaded l a)

theorem agree (k : AtHeap a m slots off s) (e : Loaded l a) :
    ∀ i < a.b.extent, mappedBytesView a.physical s ((reg s .x10).toNat + i) = localBytes a.b m i := by
  have arena : reg s .x10 = a.b.arena := by simp [reg,k.arena]
  rw [arena]
  exact k.launched.bank.view e.geometry

def child (k : AtHeap a m slots off s) (e : Loaded l a) (h : Heap (localBytes a.b m) a.b.extent) :
    Quic.HeapFree.RISCV64.Invocation :=
  ⟨s,a.b.extent,a.physical,a.footprint,StreamDropRx.viewHeap h (k.agree e)⟩

include k e

theorem args : Quic.HeapFree.RISCV64.buffers (a.calls (heapSite .linuxRV)).actualEntry (k.child e h) =
    heapArgs .linuxRV a.b a.calls := by
  have link := k.launched.link
  rw [resume_eq e] at link
  have sp : s.regs.get? .x2 = some (childSP .linuxRV a.b) := k.launched.sp
  simp only [Quic.HeapFree.RISCV64.buffers,child,heapTarget e.located,reg,k.arena,k.arg,sp,link,Option.getD_some];rfl

theorem amount : HeapFree.Registered.offsetWord (bytes a s)
    (Quic.HeapFree.RISCV64.buffers (a.calls (heapSite .linuxRV)).actualEntry (k.child e h)) = off := by
  rw [k.args e]
  exact k.launched.bank.releaseWord k.small k.value

theorem valid (pick : allocatedBlock h off = some block) :
    HeapFree.Registered.validOffset (bytes a s)
      (Quic.HeapFree.RISCV64.buffers (a.calls (heapSite .linuxRV)).actualEntry (k.child e h)) (k.child e h).heap := by
  right
  refine ⟨block,?_⟩
  rw [k.amount e]
  exact pick

theorem key : HeapFree.Registered.publicKey (bytes a s)
    (Quic.HeapFree.RISCV64.buffers (a.calls (heapSite .linuxRV)).actualEntry (k.child e h)) (k.child e h).heap =
      heapKey .linuxRV a.b a.calls h off := by
  unfold HeapFree.Registered.publicKey
  rw [k.amount e]
  change HeapFree.Registered.Public.mk _ off h.start h.top (· ∈ h.blocks) h.freeList = _
  rw [k.args e];rfl

theorem output {u : Bytes} (eq : u = HeapFree.Registered.outputBytes (bytes a s)
    (Quic.HeapFree.RISCV64.buffers (a.calls (heapSite .linuxRV)).actualEntry (k.child e h)) (k.child e h).heap) :
    Installed .linuxRV a.b (freedMemory a.b h off) u slots := by
  apply k.launched.bank.released e.geometry h (k.launched.bank.view e.geometry)
  intro i
  rw [eq,HeapFree.Registered.outputBytes,k.amount e]
  change (if (reg s .x10).toNat ≤ i ∧ i < (reg s .x10).toNat+a.b.extent then
    HeapFree.after (StreamDropRx.viewHeap h (k.agree e)) off (i-(reg s .x10).toNat)
    else (bytes a s) i) = _
  have arena : reg s .x10 = a.b.arena := by simp [reg,k.arena]
  have fact := StreamDropRx.viewAfter h (k.agree e) off
  have fact' := StreamDropRx.viewAfter h (k.launched.bank.view e.geometry) off
  split
  · rename_i hit
    rw [arena] at hit
    rw [if_pos hit,fact _ (by rw [arena];omega),fact' _ (by omega),arena]
  · rename_i hit
    rw [arena] at hit
    rw [if_neg hit]

end AtHeap

end Quic.StreamTell.RISCV64
