import Proofs.QuicStreamDropRISCV64Execute

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}



theorem zeroTail (entry : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 48)
    (pointer : HasWord s 5 (ptr (buffers a) (streamOf a))) :
    let p := buffers a
    let stream := streamOf a
    ∃ t, Steps l.actualEntry a.callee.actualEntry [event p 48 [(.write, ptr p (tailField stream), 8)]] s t ∧
      At (a := a) l t 52 ∧ Control a t ∧ HasWord t 5 (ptr (buffers a) (streamOf a)) ∧
      stateBytes (bytes a t) p = (clearTail stream).apply (stateBytes (bytes a s) p) := by
  let p := buffers a
  let stream := streamOf a
  have g := entry.geometry
  have fit : tailField stream + 8 ≤ p.extent := by
    have high : a.input.heap.start ≤ a.extent :=
      Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2
    have bound := a.input.stream.beforeHeap
    unfold streamBytes at bound
    change stream + 352 ≤ a.input.heap.start at bound
    change stream + 80 + 8 ≤ a.extent
    omega
  have align : tailField stream % 8 = 0 := by
    have right : stream % 8 = 0 := a.input.stream.aligned
    unfold tailField
    omega
  let v := ptr p (tailField stream)
  have plus : ptr p stream + 80 = v := by
    simp only [v,ptr,tailField,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have scope := (stateScope g fit align).2
  have st := one_store8 (base := 5) (src := 0) entry pc (by decide) (by decide) (by decide)
    (ptr p stream) 0 v pointer rfl 80 rfl plus scope scope.2.1
  obtain ⟨run, next⟩ := st
  have obs : observe (address l.actualEntry 48) 48 s = event p 48 [(.write,v,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry entry]
    have word : s.regs.get? .x5 = some (ptr p stream) := pointer
    simp only [observe,reg,word,Option.getD_some]
    rw [plus]
  rw [obs] at run
  have mem := storeBytes entry (stateFit g fit).2.2 scope 48 0 (show bytes a s = bytes a s from rfl)
  have frameW := MemoryFrame.store (bytes a s) v 0 (stateFit g fit).1
  refine ⟨_,run,next,⟨next.frame,store_keeps ctl.sp (by decide) (by decide),?_,?_⟩,
    store_keeps pointer (by decide) (by decide),?_⟩
  · rw [mem]; exact ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h))
  · rw [mem]; exact ctl.saved.stateWrite g frameW
  · rw [mem]; exact arenaStore g (bytes a s) fit (by decide : 0 < 2^64)

theorem zeroLost (entry : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 52)
    (pointer : HasWord s 5 (ptr (buffers a) (streamOf a))) :
    let p := buffers a
    let stream := streamOf a
    ∃ t, Steps l.actualEntry a.callee.actualEntry [event p 52 [(.write, ptr p (lostField stream), 8)]] s t ∧
      At (a := a) l t 56 ∧ Control a t ∧ HasWord t 5 (ptr (buffers a) (streamOf a)) ∧
      stateBytes (bytes a t) p = (clearLost stream).apply (stateBytes (bytes a s) p) := by
  let p := buffers a
  let stream := streamOf a
  have g := entry.geometry
  have fit : lostField stream + 8 ≤ p.extent := by
    have high : a.input.heap.start ≤ a.extent :=
      Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2
    have bound := a.input.stream.beforeHeap
    unfold streamBytes at bound
    change stream + 352 ≤ a.input.heap.start at bound
    change stream + 128 + 8 ≤ a.extent
    omega
  have align : lostField stream % 8 = 0 := by
    have right : stream % 8 = 0 := a.input.stream.aligned
    unfold lostField
    omega
  let v := ptr p (lostField stream)
  have plus : ptr p stream + 128 = v := by
    simp only [v,ptr,lostField,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have scope := (stateScope g fit align).2
  have st := one_store8 (base := 5) (src := 0) entry pc (by decide) (by decide) (by decide)
    (ptr p stream) 0 v pointer rfl 128 rfl plus scope scope.2.1
  obtain ⟨run, next⟩ := st
  have obs : observe (address l.actualEntry 52) 52 s = event p 52 [(.write,v,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry entry]
    have word : s.regs.get? .x5 = some (ptr p stream) := pointer
    simp only [observe,reg,word,Option.getD_some]
    rw [plus]
  rw [obs] at run
  have mem := storeBytes entry (stateFit g fit).2.2 scope 52 0 (show bytes a s = bytes a s from rfl)
  have frameW := MemoryFrame.store (bytes a s) v 0 (stateFit g fit).1
  refine ⟨_,run,next,⟨next.frame,store_keeps ctl.sp (by decide) (by decide),?_,?_⟩,
    store_keeps pointer (by decide) (by decide),?_⟩
  · rw [mem]; exact ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h))
  · rw [mem]; exact ctl.saved.stateWrite g frameW
  · rw [mem]; exact arenaStore g (bytes a s) fit (by decide : 0 < 2^64)

end Quic.StreamDrop.RISCV64
