import Proofs.QuicOnOpenStreamX86Saving
import Proofs.QuicOnOpenStreamProgress

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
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
   ⟨p.entry + 1, 1, [(.write, p.sp - 16, 8)]⟩]

structure Pushed (a : Invocation os) (s : Cpu) (i pc : Nat) : Prop where
  atPC : At a s pc
  saving : SavingAt a i 2 s
  sp : s.regs.rsp = (buffers a).sp - BitVec.ofNat 64 (8*(2-i))
  regs : s.regs = {a.initial.regs with rsp := s.regs.rsp}
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

theorem push_start (e : Loaded load a) : Pushed a a.initial 2 0 :=
  ⟨start e,Saving.start _ _ _ _ _,by simp [buffers,e.stack],rfl,rfl⟩

theorem push1 (e : Loaded load a) (c : Pushed a s 2 0) :
    ∃ t, Runs a [⟨(buffers a).entry + 0,1,[(.write,(buffers a).sp - 8,8)]⟩]
      s t ∧ Pushed a t 1 1 := by
  let t := op53 s
  have p := c.atPC
  have run := site0 e p
  have addr : s.regs.rsp-8 = (buffers a).sp - 8 := by
    rw [c.sp]
    bv_omega
  have loc : s.regs.rsp-8 = saveBase (buffers a) + BitVec.ofNat 64 (8*1) := by
    rw [addr]; unfold saveBase frameBase; bv_omega
  have cell := save_cell e 1 (by simp [saved])
  rw [← loc] at cell
  have val : s.regs.rbx = (saved a)[1]! := congrArg (·.rbx) c.regs
  obtain ⟨frame,mem⟩ := store_at e p.frame (t := t) (w := (saved a)[1]!)
    (.inr cell.write) (by rw [← val]; rfl)
  refine ⟨t,?_,⟨?_,p.live,frame⟩,?_,addr,?_,c.ambient⟩
  · simp only [observe,p.pc,addr] at run
    exact run
  · change s.rip + 1 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  · unfold SavingAt
    rw [mem]
    exact c.saving.step e.geometry (i := 1) loc (save_address e) cell (by simp [saved]) (by simp [saved])
      (by intros; omega)
  · unfold t op53
    rw [c.regs]

theorem push0 (e : Loaded load a) (c : Pushed a s 1 1) :
    ∃ t, Runs a [⟨(buffers a).entry + 1,1,[(.write,(buffers a).sp - 16,8)]⟩]
      s t ∧ Pushed a t 0 2 := by
  let t := op55 s
  have p := c.atPC
  have run := site1 e p
  have addr : s.regs.rsp-8 = (buffers a).sp - 16 := by
    rw [c.sp]
    bv_omega
  have loc : s.regs.rsp-8 = saveBase (buffers a) + BitVec.ofNat 64 (8*0) := by
    rw [addr]; unfold saveBase frameBase; bv_omega
  have cell := save_cell e 0 (by simp [saved])
  rw [← loc] at cell
  have val : s.regs.rbp = (saved a)[0]! := congrArg (·.rbp) c.regs
  obtain ⟨frame,mem⟩ := store_at e p.frame (t := t) (w := (saved a)[0]!)
    (.inr cell.write) (by rw [← val]; rfl)
  refine ⟨t,?_,⟨?_,p.live,frame⟩,?_,addr,?_,c.ambient⟩
  · simp only [observe,p.pc,addr] at run
    exact run
  · change s.rip + 1 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  · unfold SavingAt
    rw [mem]
    exact c.saving.step e.geometry (i := 0) loc (save_address e) cell (by simp [saved]) (by simp [saved])
      (by intros; omega)
  · unfold t op55
    rw [c.regs]


theorem push_all (e : Loaded load a) :
    ∃ t, Runs a (pushLog (buffers a)) a.initial t ∧ Pushed a t 0 2 := by
  obtain ⟨s1,r0,c1⟩ := push1 e (push_start e)
  obtain ⟨s2,r1,c2⟩ := push0 e c1
  exact ⟨s2,r0.append r1,c2⟩

end Quic.OnOpenStream.X86_64
