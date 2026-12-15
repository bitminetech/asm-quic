import Proofs.QuicStreamResetLocalRISCV64Stores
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



theorem readFlags (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 12)
    (pointer : HasWord s 13 (streamPtr a)) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
    ∃ t, Steps l.actualEntry [event p 12 [(.read,v,8)]] s t ∧
      At (a := a) l t 16 ∧ Control a t ∧ HasWord t 13 (streamPtr a) ∧
      HasWord t 5 (flags (current a s) (origin a)) ∧ current a t = current a s := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
  have g : Geometry .linuxRV p := e.geometry
  have fit : StreamDrop.flagsField (origin a) + 8 ≤ p.extent := a.input.flagsFit
  have plus : streamPtr a + 48 = v := by
    simp only [v,streamPtr,StreamDrop.flagsField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  have align : StreamDrop.flagsField (origin a) % 8 = 0 := by
    have h : origin a % 8 = 0 := a.input.slot.aligned
    unfold StreamDrop.flagsField; omega
  obtain ⟨run,next⟩ := one_load8 (src := 13) (dst := 5) e pc (by decide) (by decide) (by decide)
    (streamPtr a) pointer 48 rfl v plus (stateScope g fit align).1
  have obs : observe (address l.actualEntry 12) 12 s = event p 12 [(.read,v,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from e.link.parent]
    have word : s.regs.get? .x13 = some (streamPtr a) := pointer
    simp only [observe,reg,word,Option.getD_some]
    rw [plus]
  rw [obs] at run
  have eq : mappedBytes (mapping a s) v 8 = flags (current a s) (origin a) := by
    rw [mappedWord (show v.toNat+8 ≤ 2^64 from (stateFit g fit).2.2) rfl]
    exact stateWord g _ fit
  refine ⟨_,run,next,⟨regStep_keeps ctl.sp (by decide) (by decide) (by decide),
    regStep_keeps ctl.state (by decide) (by decide) (by decide),
    regStep_keeps ctl.offset (by decide) (by decide) (by decide),ctl.link,ctl.memory⟩,
    regStep_keeps pointer (by decide) (by decide) (by decide),?_,rfl⟩
  exact HasWord.revalue (word_set (by decide) _) eq

def recordTrace (p : Buffers) (stream : Nat) : List Event :=
  prefixTrace p ++ [event p 10 [(.write,p.state + BitVec.ofNat 64 (codeField stream),8)],
    event p 12 [(.read,p.state + BitVec.ofNat 64 (StreamDrop.flagsField stream),8)]]

theorem record (e : Loaded l a) :
    let p := buffers a
    ∃ t, Steps l.actualEntry (recordTrace p (origin a)) a.initial t ∧
      At (a := a) l t 16 ∧ Control a t ∧ HasWord t 13 (streamPtr a) ∧
      HasWord t 5 (flags (original a) (origin a)) ∧
      ∀ i < p.extent, current a t i = (recordCode (origin a) (errorCode a)).apply (original a) i := by
  obtain ⟨u,pre,pc,ctl,ptr,err,view⟩ := start e
  obtain ⟨v,wrote,pc',ctl',ptr',mem⟩ := saveCode e ctl pc ptr _ err
  obtain ⟨t,read,pc'',ctl'',ptr'',loaded,same⟩ := readFlags e ctl' pc' ptr'
  have fit : errorCode a < 2^64 :=
    StreamDropRx.readLE_bound (initialBytes a) (buffers a).error.toNat 8
  have after : ∀ i < (buffers a).extent, current a v i =
      (recordCode (origin a) (errorCode a)).apply (original a) i := by
    rw [mem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    exact StreamDrop.apply_view view _
  have preserved : flags (current a v) (origin a) = flags (original a) (origin a) := by
    apply Eq.trans _ (flags_unchanged _ _ (errorCode a))
    unfold flags
    exact congrArg (BitVec.ofNat 64) (StreamDrop.view_read after a.input.flagsFit)
  rw [preserved] at loaded
  exact ⟨t,steps_append pre (steps_append wrote read),pc'',ctl'',ptr'',loaded,same.symm ▸ after⟩

end Quic.StreamResetLocal.RISCV64
