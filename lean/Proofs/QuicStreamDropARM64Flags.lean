import Proofs.QuicStreamDropBitEight
import Proofs.QuicStreamDropARM64Clear

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

def flagTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨pcAt p 72,4,[(.read,p.state + BitVec.ofNat 64 (flagsField stream),8)]⟩,
   ⟨pcAt p 76,4,[]⟩,⟨pcAt p 80,4,[]⟩]

theorem checkDone (entry : Loaded l a) (ctl : Control a s)
    (pc : s.pc = pcAt (buffers a) 72)
    (pointer : reg s 9 = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) (buffers a)
    let done := receiveDone (stateBytes (bytes s.mem) p) stream
    ∃ t, Steps p.entry p.heapEntry (flagTrace p stream) s t ∧
      t.pc = pcAt p (if done then 84 else 104) ∧
      Control a t ∧ t.mem = s.mem ∧ reg t 9 = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)) := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) (buffers a)
  let v := p.state + BitVec.ofNat 64 (flagsField stream)
  let flags := BitVec.ofNat 64 (readLE (stateBytes (bytes s.mem) p) (flagsField stream) 8)
  have g := entry.geometry
  have fit : flagsField stream + 8 ≤ p.extent := by
    have high : a.input.heap.start ≤ a.extent :=
      Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2
    have bound : stream + 352 ≤ a.input.heap.start := a.input.stream.beforeHeap
    change stream + 48 + 8 ≤ a.extent
    omega
  have plus : reg s 9 + 48 = v := by
    rw [pointer]
    simp only [v,flagsField,BitVec.ofNat_add,BitVec.add_assoc,stream,p]
    rfl
  let m := scalar s 18
  let z := scalar m 19
  let t := scalar z 20
  have read : reg m 10 = flags := by
    change s.mem.read64 (reg s 9 + 48) = _
    rw [plus]
    have h := read_arena s.mem g.stateValid fit
    change (s.mem.read64 v).toNat = _ at h
    unfold flags
    rw [← h]
    simp
  have zero : z.pstate.z = decide (flags.getLsbD 8 = false) := by
    change ((reg m 10 &&& 256) == 0) = _
    rw [read, Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, bitEight]
  have pc18 : m.pc = pcAt p 76 := by
    change s.pc + 4 = _
    rw [pc]
    unfold pcAt
    rw [BitVec.add_assoc]; rfl
  have pc19 : z.pc = pcAt p 80 := by
    change m.pc + 4 = _
    rw [pc18]
    unfold pcAt
    rw [BitVec.add_assoc]; rfl
  have grant : Grant s 18 := by
    change s.mem.canRead (reg s 9 + 48) 8 = true
    rw [plus]
    exact ctl.read entry _ _ (Or.inl (state_inside g.stateValid fit (by decide)))
  have steps : Steps p.entry p.heapEntry (flagTrace p stream) s t := by
    have i := ctl.image entry
    have ran := scalarStep (callee := p.heapEntry) (s := s) ⟨18,by decide⟩ i ctl.live pc grant
      (scalarStep (s := m) ⟨19,by decide⟩ i ctl.live pc18 trivial
        (scalarStep (s := z) ⟨20,by decide⟩ i ctl.live pc19 trivial (.stop t)))
    have obs : observe p.entry 18 s = ⟨pcAt p 72,4,[(.read,v,8)]⟩ := by
      change Event.mk (pcAt p 72) 4 [(.read,reg s 9+48,8)] = _
      rw [plus]
    rw [obs] at ran
    exact ran
  have target : t = z.setPC (pcAt p (if flags.getLsbD 8 then 84 else 104)) := by
    change (program 0).evalInst (.bCond .EQ 24) z = _
    simp only [Program.evalInst, execInstWithSvc, ConditionHolds, zero, pc19]
    cases flags.getLsbD 8 <;> simp [State.advancePC, State.setPC, pc19, pcAt, BitVec.add_assoc]
  refine ⟨t,steps,?_⟩
  rw [target]
  refine ⟨rfl,ctl.keep rfl rfl rfl rfl ?_ rfl,rfl,pointer⟩
  intro j hi _ _
  have diff : j ≠ 10#5 := by intro h; subst j; contradiction
  change (s.regs.write 10 (s.mem.read64 (reg s 9+48))).read j = _
  simp [RegFile.write, RegFile.read, diff]

end Quic.StreamDrop.ARM64
