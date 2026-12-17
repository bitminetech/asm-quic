import Proofs.QuicConnFreeRISCV64Zero
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapFree (allocatedBlock after)
open Quic.StreamDropRx (viewHeap)
open Quic.HeapFree.Registered (returnPC)
open Quic.StreamFree (shape)

variable {rx : Site} {off : Nat} {m : Bytes}

structure Parked (a : Invocation) (s : RAMMachine) (rx : Site) (off : Nat) (m : Bytes) : Prop where
  call : Calling a s rx off
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  state : HasWord s 25 (buffers a).state
  conn : HasWord s 9 (ptr (buffers a) a.input.layout.conn)

theorem spill_scope (e : Loaded load a) (i : Nat) (hi : i < (saved a).length) :
    inside ((buffers a).stackRead .linuxRV) (saveBase (buffers a) + BitVec.ofNat 64 (8 * i)) 8 := by
  exact (save_cell e i hi).read

theorem execute_allocated (e : Loaded load a) (k : Parked a s rx off m)
    (h : Heap m a.extent) {b : Block} (nz : off ≠ 0) (pick : allocatedBlock h off = some b) :
    ∃ t, Runs a (heapLog (heapArgs (buffers a) rx) off (shape h)) s t ∧
      Control a (after h off) t ∧ t.regs.get? .PC = some (heapArgs (buffers a) rx).continuation ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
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
  let edge := a.calls.heap rx
  let args := Quic.HeapFree.RISCV64.buffers edge.actualEntry child
  have matchArgs : args = q := k.call.matching e actual
  have base : args.state = p.state := congrArg (·.state) matchArgs
  have offset : Quic.HeapFree.Registered.offsetWord (bytes a s) args = off := by
    rw [matchArgs]
    exact k.call.offset
  have owned : allocatedBlock actual off = some b := pick
  have selected : allocatedBlock child.heap (Quic.HeapFree.Registered.offsetWord (bytes a s) args) =
      some b := by rw [offset]; exact owned
  have valid : Quic.HeapFree.RISCV64.LoadedEntry edge child := nestedEntry e k.call actual (.inr ⟨b,owned⟩)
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
  have dest : edge.actualEntry = p.heapEntry := e.link.heap_target rx
  have here : Quic.HeapFree.RISCV64.Steps p.heapEntry (Quic.HeapFree.RISCV64.releaseTrace q actual b) s t := by
    rw [dest,matchArgs] at run
    exact run
  have path : Runs a (heapLog q off (shape h)) s t := by
    rw [heapLog, if_neg nz]
    have same := (Quic.StreamDrop.RISCV64.releaseTrace_view q h agree b).trans
      (Quic.StreamFree.RISCV64.heapLog_eq (p := q) (h := h) pick).symm
    exact Eq.mp (congrArg (fun es => Runs a es s t) same)
      (heap_path e checked (rx := rx) (h := actual) (b := b) here)
  refine ⟨t,path,?_,ret.trans (congrArg some (return_address e rx).symm),(fr.1 .x18 (by simp [ScratchRegister])).symm,(fr.1 .x19 (by simp [ScratchRegister])).symm,(fr.1 .x20 (by simp [ScratchRegister])).symm⟩
  exact ⟨k.call.frame.after_heap fr updated,updated.view,spill,
    (fr.1 .x2 (by simp [ScratchRegister])).symm.trans k.call.sp,
    (fr.1 .x25 (by simp [ScratchRegister])).symm.trans k.state,
    (fr.1 .x9 (by simp [ScratchRegister])).symm.trans k.conn⟩

theorem execute_null (e : Loaded load a) (k : Parked a s rx off m)
    (h : Heap m a.extent) (zero : off = 0) :
    ∃ t, Runs a (heapLog (heapArgs (buffers a) rx) off (shape h)) s t ∧
      Control a (after h off) t ∧ t.regs.get? .PC = some (heapArgs (buffers a) rx).continuation ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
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
  let edge := a.calls.heap rx
  let args := Quic.HeapFree.RISCV64.buffers edge.actualEntry child
  have matchArgs : args = q := k.call.matching e actual
  have base : args.state = p.state := congrArg (·.state) matchArgs
  have offset : Quic.HeapFree.Registered.offsetWord (bytes a s) args = off := by
    rw [matchArgs]
    exact k.call.offset
  have selected := offset.trans zero
  have valid : Quic.HeapFree.RISCV64.LoadedEntry edge child := nestedEntry e k.call actual (.inl zero)
  have checked : check a .heap s := callee_check (a := a) (rx := rx) valid rfl rfl rfl rfl
  obtain ⟨t,ran,abi,_,mem⟩ := Quic.HeapFree.RISCV64.zero_execution valid selected
  have run : Quic.HeapFree.RISCV64.Steps edge.actualEntry
      (Quic.HeapFree.RISCV64.zeroTrace args) s t := ran.2.1
  have fr : ResidentFrame a.footprint s t := abi.2.2
  have ret : t.regs.get? .PC = some (returnPC edge) := abi.1
  have result : bytes a t = Quic.HeapFree.Registered.outputBytes (bytes a s) args actual := by
    rw [Quic.HeapFree.Registered.output_zero selected]
    exact bytes_mem_congr mem
  have updated : Updated p (bytes a s) (bytes a t) (after h off) :=
    heap_updated (q := args) base rfl offset h agree result
  have spill : Spill (saveBase p) (saved a) (bytes a t) :=
    k.spill.keep (fun i hi => updated.word e.geometry (spill_scope e i hi))
  have dest : edge.actualEntry = p.heapEntry := e.link.heap_target rx
  have here : Quic.HeapFree.RISCV64.Steps p.heapEntry (Quic.HeapFree.RISCV64.zeroTrace q) s t := by
    rw [dest,matchArgs] at run
    exact run
  have path : Runs a (heapLog q off (shape h)) s t := by
    rw [heapLog, if_pos zero]
    exact zero_path e checked (rx := rx) here
  refine ⟨t,path,?_,ret.trans (congrArg some (return_address e rx).symm),(fr.1 .x18 (by simp [ScratchRegister])).symm,(fr.1 .x19 (by simp [ScratchRegister])).symm,(fr.1 .x20 (by simp [ScratchRegister])).symm⟩
  exact ⟨k.call.frame.after_heap fr updated,updated.view,spill,
    (fr.1 .x2 (by simp [ScratchRegister])).symm.trans k.call.sp,
    (fr.1 .x25 (by simp [ScratchRegister])).symm.trans k.state,
    (fr.1 .x9 (by simp [ScratchRegister])).symm.trans k.conn⟩

theorem execute_release (e : Loaded load a) (k : Parked a s rx off m)
    (h : Heap m a.extent) (valid : off = 0 ∨ ∃ b, allocatedBlock h off = some b) :
    ∃ t, Runs a (heapLog (heapArgs (buffers a) rx) off (shape h)) s t ∧
      Control a (after h off) t ∧ t.regs.get? .PC = some (heapArgs (buffers a) rx).continuation ∧
      t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  by_cases zero : off = 0
  · exact execute_null e k h zero
  obtain ⟨b,pick⟩ := valid.resolve_left zero
  exact execute_allocated e k h zero pick

end Quic.ConnFree.RISCV64
