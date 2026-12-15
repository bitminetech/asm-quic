import Proofs.QuicStreamResetLocalRISCV64Prefix
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}


theorem saveCode (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 10)
    (pointer : HasWord s 13 (streamPtr a)) (value : Address)
    (src : HasWord s 14 value) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (codeField (origin a))
    ∃ t, Steps l.actualEntry [event p 10 [(.write,v,8)]] s t ∧
      At (a := a) l t 12 ∧ Control a t ∧ HasWord t 13 (streamPtr a) ∧
      current a t = (Write.mk (codeField (origin a)) 8 value.toNat).apply (current a s) := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (codeField (origin a))
  have g : Geometry .linuxRV p := e.geometry
  have fit : codeField (origin a) + 8 ≤ p.extent := a.input.codeFit
  have plus : streamPtr a + 64 = v := by
    simp only [v,streamPtr,codeField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  have align : codeField (origin a) % 8 = 0 := by
    have h : origin a % 8 = 0 := a.input.slot.aligned
    unfold codeField
    omega
  have scope := (stateScope g fit align).2
  obtain ⟨run,next⟩ := one_store8 (base := 13) (src := 14) e pc (by decide) (by decide) (by decide)
    (streamPtr a) value v pointer src 64 rfl plus scope scope.2.1
  have obs : observe (address l.actualEntry 10) 10 s = event p 10 [(.write,v,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from e.link.parent]
    have word : s.regs.get? .x13 = some (streamPtr a) := pointer
    simp only [observe,reg,word,Option.getD_some]
    rw [plus]
  rw [obs] at run
  have mem := storeBytes (v := v) e (stateFit g fit).2.2 scope 10 value (show bytes a s = bytes a s from rfl)
  have frameW := MemoryFrame.store (bytes a s) v value (stateFit g fit).1
  refine ⟨_,run,next,⟨store_keeps ctl.sp (by decide) (by decide),
    store_keeps ctl.state (by decide) (by decide),store_keeps ctl.offset (by decide) (by decide),?_,?_⟩,
    store_keeps pointer (by decide) (by decide),?_⟩
  · rw [mem]; exact (frameW.stack g (d := 8) (by decide)).trans ctl.link
  · rw [mem]; exact ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h))
  · unfold current
    rw [mem]
    simpa using arenaStore g (bytes a s) fit value.isLt

theorem saveFlags (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 56)
    (pointer : HasWord s 13 (streamPtr a)) (value : Address)
    (src : HasWord s 5 value) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
    ∃ t, Steps l.actualEntry [event p 56 [(.write,v,8)]] s t ∧
      At (a := a) l t 60 ∧ Control a t ∧ HasWord t 13 (streamPtr a) ∧
      current a t = (Write.mk (StreamDrop.flagsField (origin a)) 8 value.toNat).apply (current a s) := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
  have g : Geometry .linuxRV p := e.geometry
  have fit : StreamDrop.flagsField (origin a) + 8 ≤ p.extent := a.input.flagsFit
  have plus : streamPtr a + 48 = v := by
    simp only [v,streamPtr,StreamDrop.flagsField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  have align : StreamDrop.flagsField (origin a) % 8 = 0 := by
    have h : origin a % 8 = 0 := a.input.slot.aligned
    unfold StreamDrop.flagsField
    omega
  have scope := (stateScope g fit align).2
  obtain ⟨run,next⟩ := one_store8 (base := 13) (src := 5) e pc (by decide) (by decide) (by decide)
    (streamPtr a) value v pointer src 48 rfl plus scope scope.2.1
  have obs : observe (address l.actualEntry 56) 56 s = event p 56 [(.write,v,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from e.link.parent]
    have word : s.regs.get? .x13 = some (streamPtr a) := pointer
    simp only [observe,reg,word,Option.getD_some]
    rw [plus]
  rw [obs] at run
  have mem := storeBytes (v := v) e (stateFit g fit).2.2 scope 56 value (show bytes a s = bytes a s from rfl)
  have frameW := MemoryFrame.store (bytes a s) v value (stateFit g fit).1
  refine ⟨_,run,next,⟨store_keeps ctl.sp (by decide) (by decide),
    store_keeps ctl.state (by decide) (by decide),store_keeps ctl.offset (by decide) (by decide),?_,?_⟩,
    store_keeps pointer (by decide) (by decide),?_⟩
  · rw [mem]; exact (frameW.stack g (d := 8) (by decide)).trans ctl.link
  · rw [mem]; exact ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h))
  · unfold current
    rw [mem]
    simpa using arenaStore g (bytes a s) fit value.isLt

end Quic.StreamResetLocal.RISCV64
