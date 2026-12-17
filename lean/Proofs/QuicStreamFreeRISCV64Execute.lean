import Proofs.QuicStreamFreeRISCV64Effect
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap)
open Quic.HeapFree.Registered (returnPC)
variable {rx : Bool} {off : Nat} {m : Bytes}

structure Parked (a : Invocation) (s : RAMMachine) (rx : Bool) (off : Nat) (m : Bytes) : Prop where
  call : Calling a s rx off
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  state : HasWord s 25 (buffers a).state
  stream : HasWord s 18 (ptr (buffers a) a.input.layout.stream)
  conn : HasWord s 19 (ptr (buffers a) a.input.layout.conn)

theorem spill_scope (e : Loaded load a) (i : Nat) (hi : i < (saved a).length) :
    inside ((buffers a).stackRead .linuxRV) (saveBase (buffers a) + BitVec.ofNat 64 (8 * i)) 8 := by
  let p := buffers a
  have sz := sizes p
  change i < 13 at hi
  have base : saveBase p = p.stackBase .linuxRV := by
    unfold saveBase frameBase Buffers.stackBase
    rw [sz.stack]
    rfl
  rw [base]
  exact e.geometry.frameRead (by rw [sz.stack,sz.caller]; omega) (by decide)

theorem execute_release (e : Loaded load a) (k : Parked a s rx off m)
    (h : Heap m a.extent) {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ t, Runs a (heapLog (heapArgs (buffers a) rx) off (shape h)) s t ∧
      Control a (after h off) t ∧ t.regs.get? .PC = some (heapArgs (buffers a) rx).continuation := by
  let p := buffers a
  let q := heapArgs p rx
  let observed : Bytes := fun i => bytes a s ((reg s .x10).toNat + i)
  have agree : ∀ i < a.extent, observed i = m i := by
    intro i hi
    unfold observed
    rw [reg10 (s := s) (v := (buffers a).state) k.call.arg0]
    exact k.view i hi
  let actual := viewHeap h agree
  let child := heapInvocation a s actual
  let edge := a.calls.release rx
  let args := Quic.HeapFree.RISCV64.buffers edge.actualEntry child
  have matchArgs : args = q := k.call.matching e actual
  have base : args.state = p.state := congrArg (·.state) matchArgs
  have offset : Quic.HeapFree.Registered.offsetWord (bytes a s) args = off := by
    rw [matchArgs]
    exact k.call.offset
  have owned : allocatedBlock actual off = some b := pick
  have selected : allocatedBlock child.heap (Quic.HeapFree.Registered.offsetWord (bytes a s) args) =
      some b := by rw [offset]; exact owned
  have valid : Quic.HeapFree.RISCV64.LoadedEntry edge child := nestedEntry e k.call actual owned
  have checked : check a .heap s := callee_check (a := a) (rx := rx) valid rfl rfl rfl rfl
  obtain ⟨t,ran,abi,_,result⟩ := Quic.HeapFree.RISCV64.release_execution valid b selected
  have run : Quic.HeapFree.RISCV64.Steps edge.actualEntry
      (Quic.HeapFree.RISCV64.releaseTrace args actual b) s t := ran.2.1
  have fr : ResidentFrame a.footprint s t := abi.2.2
  have ret : t.regs.get? .PC = some (returnPC edge) := abi.1
  have updated : Updated p (bytes a s) (bytes a t) (after h off) :=
    heap_updated (q := args) base rfl offset h agree result
  have spill : Spill (saveBase p) (saved a) (bytes a t) :=
    k.spill.keep (fun i hi => updated.word e.geometry (spill_scope e i hi))
  have dest : edge.actualEntry = p.heapEntry := e.link.heap rx
  have here : Quic.HeapFree.RISCV64.Steps p.heapEntry (Quic.HeapFree.RISCV64.releaseTrace q actual b) s t := by
    rw [dest,matchArgs] at run
    exact run
  have path : Runs a (heapLog q off (shape h)) s t := by
    have same := (Quic.StreamDrop.RISCV64.releaseTrace_view q h agree b).trans
      (heapLog_eq (p := q) (h := h) pick).symm
    exact Eq.mp (congrArg (fun es => Runs a es s t) same)
      (heap_path e checked (rx := rx) (h := actual) (b := b) here)
  refine ⟨t,path,?_,ret.trans (congrArg some (return_address e rx).symm)⟩
  exact ⟨k.call.frame.after_heap fr updated,updated.view,spill,
    (fr.1 .x2 (by simp [ScratchRegister])).symm.trans k.call.sp,
    (fr.1 .x25 (by simp [ScratchRegister])).symm.trans k.state,
    (fr.1 .x18 (by simp [ScratchRegister])).symm.trans k.stream,
    (fr.1 .x19 (by simp [ScratchRegister])).symm.trans k.conn⟩

end Quic.StreamFree.RISCV64
