import Proofs.QuicOnStreamWriteX86Saving
import Proofs.QuicOnStreamWriteProgress

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def pushLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 1, [(.write, p.sp - 8, 8)]⟩,
   ⟨p.entry + 1, 1, [(.write, p.sp - 16, 8)]⟩,
   ⟨p.entry + 2, 2, [(.write, p.sp - 24, 8)]⟩,
   ⟨p.entry + 4, 2, [(.write, p.sp - 32, 8)]⟩]

structure Pushed (a : Invocation os) (s : Cpu) (i pc : Nat) : Prop where
  atPC : At a s pc
  saving : SavingAt a i 4 s
  sp : s.regs.rsp = (buffers a).sp - BitVec.ofNat 64 (8*(4-i))
  regs : s.regs = {a.initial.regs with rsp := s.regs.rsp}
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

theorem push_start (e : Loaded load a) : Pushed a a.initial 4 0 :=
  ⟨start e,Saving.start _ _ _ _ _,by simp [buffers,e.stack],rfl,rfl⟩

theorem push3 (e : Loaded load a) (c : Pushed a s 4 0) :
    ∃ t, Runs a [⟨(buffers a).entry + 0,1,[(.write,(buffers a).sp - 8,8)]⟩]
      s t ∧ Pushed a t 3 1 := by
  let t := op53 s
  have p := c.atPC
  have run := site0 e p
  have addr : s.regs.rsp-8 = (buffers a).sp - 8 := by
    rw [c.sp]
    bv_omega
  have loc : s.regs.rsp-8 = saveBase (buffers a) + BitVec.ofNat 64 (8*3) := by
    rw [addr]; unfold saveBase frameBase; bv_omega
  have cell := save_cell e 3 (by simp [saved])
  rw [← loc] at cell
  have val : s.regs.rbx = (saved a)[3]! := congrArg (·.rbx) c.regs
  obtain ⟨frame,mem⟩ := store_at e p.frame (t := t) (w := (saved a)[3]!)
    (.inr cell.write) (by rw [← val]; rfl)
  refine ⟨t,?_,⟨?_,p.live,frame⟩,?_,addr,?_,c.ambient⟩
  · simp only [observe,p.pc,addr] at run
    exact run
  · change s.rip + 1 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  · unfold SavingAt
    rw [mem]
    exact c.saving.step e.geometry (i := 3) loc (save_address e) cell (by simp [saved]) (by simp [saved])
      (by intros; omega)
  · unfold t op53
    rw [c.regs]

theorem push2 (e : Loaded load a) (c : Pushed a s 3 1) :
    ∃ t, Runs a [⟨(buffers a).entry + 1,1,[(.write,(buffers a).sp - 16,8)]⟩]
      s t ∧ Pushed a t 2 2 := by
  let t := op55 s
  have p := c.atPC
  have run := site1 e p
  have addr : s.regs.rsp-8 = (buffers a).sp - 16 := by
    rw [c.sp]
    bv_omega
  have loc : s.regs.rsp-8 = saveBase (buffers a) + BitVec.ofNat 64 (8*2) := by
    rw [addr]; unfold saveBase frameBase; bv_omega
  have cell := save_cell e 2 (by simp [saved])
  rw [← loc] at cell
  have val : s.regs.rbp = (saved a)[2]! := congrArg (·.rbp) c.regs
  obtain ⟨frame,mem⟩ := store_at e p.frame (t := t) (w := (saved a)[2]!)
    (.inr cell.write) (by rw [← val]; rfl)
  refine ⟨t,?_,⟨?_,p.live,frame⟩,?_,addr,?_,c.ambient⟩
  · simp only [observe,p.pc,addr] at run
    exact run
  · change s.rip + 1 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  · unfold SavingAt
    rw [mem]
    exact c.saving.step e.geometry (i := 2) loc (save_address e) cell (by simp [saved]) (by simp [saved])
      (by intros; omega)
  · unfold t op55
    rw [c.regs]

theorem push1 (e : Loaded load a) (c : Pushed a s 2 2) :
    ∃ t, Runs a [⟨(buffers a).entry + 2,2,[(.write,(buffers a).sp - 24,8)]⟩]
      s t ∧ Pushed a t 1 4 := by
  let t := op4154 s
  have p := c.atPC
  have run := site2 e p
  have addr : s.regs.rsp-8 = (buffers a).sp - 24 := by
    rw [c.sp]
    bv_omega
  have loc : s.regs.rsp-8 = saveBase (buffers a) + BitVec.ofNat 64 (8*1) := by
    rw [addr]; unfold saveBase frameBase; bv_omega
  have cell := save_cell e 1 (by simp [saved])
  rw [← loc] at cell
  have val : s.regs.r12 = (saved a)[1]! := congrArg (·.r12) c.regs
  obtain ⟨frame,mem⟩ := store_at e p.frame (t := t) (w := (saved a)[1]!)
    (.inr cell.write) (by rw [← val]; rfl)
  refine ⟨t,?_,⟨?_,p.live,frame⟩,?_,addr,?_,c.ambient⟩
  · simp only [observe,p.pc,addr] at run
    exact run
  · change s.rip + 2 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  · unfold SavingAt
    rw [mem]
    exact c.saving.step e.geometry (i := 1) loc (save_address e) cell (by simp [saved]) (by simp [saved])
      (by intros; omega)
  · unfold t op4154
    rw [c.regs]

theorem push0 (e : Loaded load a) (c : Pushed a s 1 4) :
    ∃ t, Runs a [⟨(buffers a).entry + 4,2,[(.write,(buffers a).sp - 32,8)]⟩]
      s t ∧ Pushed a t 0 6 := by
  let t := op4155 s
  have p := c.atPC
  have run := site3 e p
  have addr : s.regs.rsp-8 = (buffers a).sp - 32 := by
    rw [c.sp]
    bv_omega
  have loc : s.regs.rsp-8 = saveBase (buffers a) + BitVec.ofNat 64 (8*0) := by
    rw [addr]; unfold saveBase frameBase; bv_omega
  have cell := save_cell e 0 (by simp [saved])
  rw [← loc] at cell
  have val : s.regs.r13 = (saved a)[0]! := congrArg (·.r13) c.regs
  obtain ⟨frame,mem⟩ := store_at e p.frame (t := t) (w := (saved a)[0]!)
    (.inr cell.write) (by rw [← val]; rfl)
  refine ⟨t,?_,⟨?_,p.live,frame⟩,?_,addr,?_,c.ambient⟩
  · simp only [observe,p.pc,addr] at run
    exact run
  · change s.rip + 2 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  · unfold SavingAt
    rw [mem]
    exact c.saving.step e.geometry (i := 0) loc (save_address e) cell (by simp [saved]) (by simp [saved])
      (by intros; omega)
  · unfold t op4155
    rw [c.regs]

theorem push_all (e : Loaded load a) :
    ∃ t, Runs a (pushLog (buffers a)) a.initial t ∧ Pushed a t 0 6 := by
  obtain ⟨s1,r0,c1⟩ := push3 e (push_start e)
  obtain ⟨s2,r1,c2⟩ := push2 e c1
  obtain ⟨s3,r2,c3⟩ := push1 e c2
  obtain ⟨s4,r3,c4⟩ := push0 e c3
  exact ⟨s4,r0.append (r1.append (r2.append r3)),c4⟩

end Quic.OnStreamWrite.X86_64
