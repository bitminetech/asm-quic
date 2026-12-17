import Proofs.QuicStreamFreeX86Read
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

set_option maxHeartbeats 550000

variable {m : Bytes} {i j : Nat} {v : Address}

theorem compare_head (e : Loaded load a) (h : ReadHead a m s j)
    (bound : j < 2^64) :
    ∃ t, Runs a ((compareLog (buffers a) a.input.layout).drop 2) s t ∧
      Control a m t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 (if j = a.input.layout.index then 191 else 205) ∧
      Wanted a t ∧ Candidate t j := by
  have c := h.control
  have same := index_eq e bound
  have wanted := h.wanted
  unfold Wanted at wanted
  have p47 : At a s 186 := c.atPC h.pc
  let u48 : Cpu := {s with flags := Flags.sub .q s.regs.rax s.regs.r13 s.flags, rip := s.rip+3}
  have r47 := site47 e p47
  have p48 : At a u48 189 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  let u49 := op750e u48
  have r48 := site48 e p48
  have test : Cc.ne.eval u48.flags = decide (j ≠ a.input.layout.index) := by
    refine (Quic.RxLimits.X86_64.cmp_ne s.regs.rax s.regs.r13 s.flags).trans ?_
    rw [h.link,wanted]
    simp only [ne_eq,eq_comm (a := BitVec.ofNat 64 a.input.layout.index),same]
  have path : Runs a ((compareLog (buffers a) a.input.layout).drop 2) s u49 := by
    have run := r47.append r48
    simp [observe,p47.pc,p48.pc] at run
    exact run
  have target : u48.rip+2+(14) =
      (buffers a).entry + BitVec.ofNat 64 205 := by
    rw [p48.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have valid := code_canonical e 205 (by decide)
  refine ⟨_,path,?_⟩
  unfold u49 op750e
  simp only [test,decide_eq_true_eq]
  by_cases eq : j = a.input.layout.index
  · simp only [if_pos eq,if_neg (show ¬ (j ≠ a.input.layout.index) from fun ne => ne eq)]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link⟩
    change u48.rip + 2 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  · simp only [if_neg eq,if_pos eq,Cpu.setRipChecked,target,valid,if_true]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link⟩
    trivial

theorem compare_next (e : Loaded load a) (h : ReadNext a m s i j)
    (bound : j < 2^64) :
    ∃ t, Runs a ((nextLog (buffers a) a.input.layout i).drop 3) s t ∧
      Control a m t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 (if j = a.input.layout.index then 264 else 259) ∧
      Wanted a t ∧ t.regs.rcx = BitVec.ofNat 64 j ∧
      t.regs.rax = (ptr (buffers a) (a.input.layout.slot i)) := by
  have c := h.control
  have same := index_eq e bound
  have wanted := h.wanted
  unfold Wanted at wanted
  have p63 : At a s 254 := c.atPC h.pc
  let u64 : Cpu := {s with flags := Flags.sub .q s.regs.rcx s.regs.r13 s.flags, rip := s.rip+3}
  have r63 := site63 e p63
  have p64 : At a u64 257 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  let u65 := op7405 u64
  have r64 := site64 e p64
  have test : Cc.e.eval u64.flags = decide (j = a.input.layout.index) := by
    refine (Quic.RxLimits.X86_64.cmp_e s.regs.rcx s.regs.r13 s.flags).trans ?_
    rw [h.link,wanted]
    simp only [ne_eq,same]
  have path : Runs a ((nextLog (buffers a) a.input.layout i).drop 3) s u65 := by
    have run := r63.append r64
    simp [observe,p63.pc,p64.pc] at run
    exact run
  have target : u64.rip+2+(5) =
      (buffers a).entry + BitVec.ofNat 64 264 := by
    rw [p64.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have valid := code_canonical e 264 (by decide)
  refine ⟨_,path,?_⟩
  unfold u65 op7405
  simp only [test,decide_eq_true_eq]
  by_cases eq : j = a.input.layout.index
  · simp only [if_pos eq,Cpu.setRipChecked,target,valid,if_true]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link,h.slot⟩
    trivial
  · simp only [if_neg eq]
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,?_,wanted,h.link,h.slot⟩
    change u64.rip + 2 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl

theorem retry (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 259) (w : Wanted a s)
    (next : s.regs.rcx = BitVec.ofNat 64 j) :
    ∃ t, Runs a (retryLog (buffers a)) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 205 ∧ Wanted a t ∧ Candidate t j := by
  have p : At a s 259 := c.atPC pc
  let u := op4889c8 s
  have pc' : u.rip = (buffers a).entry + BitVec.ofNat 64 262 := by
    change s.rip+3 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have aim : u.rip+2+(-59) = (buffers a).entry + BitVec.ofNat 64 205 := by
    rw [pc',BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have step := site66 e (s := u) ⟨pc',c.live,c.frame⟩ (by rw [aim]; exact code_canonical e _ (by decide))
  refine ⟨opebc5 u,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,aim,w,next⟩
  have run := (site65 e p).append step
  simp [observe,pc,pc'] at run
  exact run

end Quic.StreamFree.X86_64
