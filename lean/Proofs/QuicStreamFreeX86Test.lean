import Proofs.QuicStreamFreeX86Control
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {q : Address}

theorem send_test (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 60)
    (value : BitVec.ofNat 64 (readLE m (a.input.layout.stream + 72) 8) = q) :
    ∃ t, Runs a (sendTest (buffers a) a.input.layout) s t ∧ Control a m t ∧
      t.regs.rdi = q ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 (if q = 0 then 97 else 69) := by
  have fit : a.input.layout.stream + 72 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have field : s.regs.rbp + 72 = ptr (buffers a) (a.input.layout.stream + 72) := by
    rw [c.stream]
    exact ptr_add _ _ 72
  have first : At a s 60 := c.atPC pc
  let u := op488b7d48 s
  have read : u.regs.rdi = q := by
    change s.mem.readSize .q (s.regs.rbp + 72) = q
    rw [field]
    exact (c.read e fit).trans value
  have step1 := site18 e first
  have upc : u.rip = (buffers a).entry + BitVec.ofNat 64 64 := by
    change s.rip + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have step2 := site19 e (s := u) ⟨upc,c.live,c.frame⟩
  let v := op4885ff u
  have vpc : v.rip = (buffers a).entry + BitVec.ofNat 64 67 := by
    change u.rip + 3 = _
    rw [upc,BitVec.add_assoc]
    rfl
  have step3 := site20 e (s := v) ⟨vpc,c.live,c.frame⟩
  have run : Runs a (sendTest (buffers a) a.input.layout) s (op741c v) := by
    have h := (step1.append step2).append step3
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at h
    change Runs a [⟨s.rip,4,[(.read,s.regs.rbp + 72,8)]⟩,⟨u.rip,3,[]⟩,⟨v.rip,2,[]⟩] s (op741c v) at h
    rw [pc,upc,vpc,c.stream] at h
    exact h
  have zf : Cc.e.eval v.flags = decide (q = 0) := by
    rw [← read]
    exact Quic.HeapFree.X86_64.flag_zero u u.regs.rdi
  have target : v.rip+2+28 = (buffers a).entry + BitVec.ofNat 64 97 := by
    rw [vpc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have valid := code_canonical e 97 (by decide)
  refine ⟨_,run,?_⟩
  unfold op741c
  simp only [zf,decide_eq_true_eq]
  split
  · simp only [Cpu.setRipChecked,target,valid,if_true]
    exact ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,read,trivial⟩
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,read,?_⟩
    change v.rip + 2 = _
    rw [vpc,BitVec.add_assoc]
    rfl

theorem receive_test (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 97)
    (value : BitVec.ofNat 64 (readLE m (a.input.layout.stream + 304) 8) = q) :
    ∃ t, Runs a (receiveTest (buffers a) a.input.layout) s t ∧ Control a m t ∧
      t.regs.rdi = q ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 (if q = 0 then 140 else 109) := by
  have fit : a.input.layout.stream + 304 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have field : s.regs.rbp + 304 = ptr (buffers a) (a.input.layout.stream + 304) := by
    rw [c.stream]
    exact ptr_add _ _ 304
  have first : At a s 97 := c.atPC pc
  let u := op488bbd30010000 s
  have read : u.regs.rdi = q := by
    change s.mem.readSize .q (s.regs.rbp + 304) = q
    rw [field]
    exact (c.read e fit).trans value
  have step1 := site28 e first
  have upc : u.rip = (buffers a).entry + BitVec.ofNat 64 104 := by
    change s.rip + 7 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have step2 := site29 e (s := u) ⟨upc,c.live,c.frame⟩
  let v := op4885ff u
  have vpc : v.rip = (buffers a).entry + BitVec.ofNat 64 107 := by
    change u.rip + 3 = _
    rw [upc,BitVec.add_assoc]
    rfl
  have step3 := site30 e (s := v) ⟨vpc,c.live,c.frame⟩
  have run : Runs a (receiveTest (buffers a) a.input.layout) s (op741f v) := by
    have h := (step1.append step2).append step3
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at h
    change Runs a [⟨s.rip,7,[(.read,s.regs.rbp + 304,8)]⟩,⟨u.rip,3,[]⟩,⟨v.rip,2,[]⟩] s (op741f v) at h
    rw [pc,upc,vpc,c.stream] at h
    exact h
  have zf : Cc.e.eval v.flags = decide (q = 0) := by
    rw [← read]
    exact Quic.HeapFree.X86_64.flag_zero u u.regs.rdi
  have target : v.rip+2+31 = (buffers a).entry + BitVec.ofNat 64 140 := by
    rw [vpc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have valid := code_canonical e 140 (by decide)
  refine ⟨_,run,?_⟩
  unfold op741f
  simp only [zf,decide_eq_true_eq]
  split
  · simp only [Cpu.setRipChecked,target,valid,if_true]
    exact ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,read,trivial⟩
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,read,?_⟩
    change v.rip + 2 = _
    rw [vpc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.X86_64
