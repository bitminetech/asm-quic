import Proofs.QuicStreamResetLocalX86Stores
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}



theorem readFlags (e : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 17)
    (pointer : s.regs.rcx = streamPtr a) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
    ∃ t, Steps p.entry [⟨addr p.entry 17,4,[(.read,v,8)]⟩] s t ∧
      t.rip = addr (buffers a).entry 21 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      t.regs.rax = (flags (current a s) (origin a)) ∧ current a t = current a s := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
  have g : Geometry os.profile p := e.geometry
  have fit : StreamDrop.flagsField (origin a) + 8 ≤ p.extent := a.input.flagsFit
  have plus : s.regs.rcx + 48 = v := by
    rw [pointer]
    simp only [v,streamPtr,StreamDrop.flagsField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  let t := scalar p.entry s 17
  have run := scalarStep (s := s) 17 (by decide) (ctl.image e) pc ctl.live
    (codePC e) (by intro h; contradiction) (by intro h; contradiction) (.stop t)
  have obs : observe p.entry 17 s = ⟨addr p.entry 17,4,[(.read,v,8)]⟩ := by
    change Event.mk _ _ [(.read,s.regs.rcx + 48,8)] = _
    rw [plus]; rfl
  rw [obs] at run
  refine ⟨t,run,rfl,ctl.keep e rfl rfl rfl ?_ rfl rfl (StreamDrop.X86_64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · intro j hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change s.mem.readSize .q (s.regs.rcx + 48) = _
    rw [plus]
    have h := arenaRead s.mem g fit
    change (s.mem.readSize .q v).toNat = readLE (current a s) _ _ at h
    unfold flags
    rw [← h]; simp

def recordTrace (p : Buffers) (stream : Nat) : List Event :=
  prefixTrace p ++ [⟨addr p.entry 13,4,[(.write,p.state + BitVec.ofNat 64 (codeField stream),8)]⟩,
    ⟨addr p.entry 17,4,[(.read,p.state + BitVec.ofNat 64 (StreamDrop.flagsField stream),8)]⟩]

theorem record (e : Loaded l a) :
    let p := buffers a
    ∃ t, Steps p.entry (recordTrace p (origin a)) a.initial t ∧
      t.rip = addr (buffers a).entry 21 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      t.regs.rax = (flags (original a) (origin a)) ∧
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

end Quic.StreamResetLocal.X86_64
