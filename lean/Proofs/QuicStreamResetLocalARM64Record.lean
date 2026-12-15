import Proofs.QuicStreamResetLocalARM64Stores
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}



theorem readFlags (e : Loaded l a) (ctl : Control a s) (pc : s.pc = (buffers a).entry + 24)
    (pointer : reg s 3 = streamPtr a) :
    let p := buffers a
    let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
    ∃ t, Steps p.entry [⟨p.entry + 24,4,[(.read,v,8)]⟩] s t ∧
      t.pc = (buffers a).entry + 28 ∧ Control a t ∧ reg t 3 = streamPtr a ∧
      reg t 9 = (flags (current a s) (origin a)) ∧ current a t = current a s := by
  let p := buffers a
  let v := p.state + BitVec.ofNat 64 (StreamDrop.flagsField (origin a))
  have g : Geometry os.profile p := e.geometry
  have fit : StreamDrop.flagsField (origin a) + 8 ≤ p.extent := a.input.flagsFit
  have plus : reg s 3 + 48 = v := by
    rw [pointer]
    simp only [v,streamPtr,StreamDrop.flagsField,BitVec.ofNat_add,BitVec.add_assoc,p]
    rfl
  let t := scalar s 6
  have grant : Grant s 6 := by
    change s.mem.canRead (reg s 3 + 48) 8 = true
    rw [plus]
    exact ctl.memory.readable _ _ (e.readable _ _ (Or.inl (g.stateInside fit)))
  have run := scalarStep (s := s) ⟨6,by decide⟩ (ctl.image e) ctl.live pc grant (.stop t)
  have obs : observe p.entry 6 s = ⟨p.entry + 24,4,[(.read,v,8)]⟩ := by
    change Event.mk _ _ [(.read,reg s 3 + 48,8)] = _
    rw [plus]; rfl
  rw [obs] at run
  refine ⟨t,run,?_,ctl.keep e rfl rfl rfl ?_ rfl rfl (StreamDrop.ARM64.MemoryFrame.refl _ _),pointer,?_,rfl⟩
  · change s.pc + 4 = _
    rw [pc]; bv_omega
  · intro j high _ _
    have h : j ≠ 9#5 := by intro z; subst j; simp at high
    change (s.regs.write 9 (s.mem.read64 (reg s 3 + 48))).read j = _
    simp [RegFile.write,RegFile.read,h]
  · change s.mem.read64 (reg s 3 + 48) = _
    rw [plus]
    have h := arenaRead s.mem g fit
    change (s.mem.read64 v).toNat = readLE (current a s) _ _ at h
    unfold flags
    rw [← h]; simp

def recordTrace (p : Buffers) (stream : Nat) : List Event :=
  prefixTrace p ++ [⟨p.entry + 20,4,[(.write,p.state + BitVec.ofNat 64 (codeField stream),8)]⟩,
    ⟨p.entry + 24,4,[(.read,p.state + BitVec.ofNat 64 (StreamDrop.flagsField stream),8)]⟩]

theorem record (e : Loaded l a) :
    let p := buffers a
    ∃ t, Steps p.entry (recordTrace p (origin a)) a.initial t ∧
      t.pc = (buffers a).entry + 28 ∧ Control a t ∧ reg t 3 = streamPtr a ∧
      reg t 9 = (flags (original a) (origin a)) ∧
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

end Quic.StreamResetLocal.ARM64
