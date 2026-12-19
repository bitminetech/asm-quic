import Proofs.QuicOnLossTimerX86Restore

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 512, 4, []⟩,
   ⟨p.entry + 516, 2, [(.read, p.sp - 48, 8)]⟩,
   ⟨p.entry + 518, 2, [(.read, p.sp - 40, 8)]⟩,
   ⟨p.entry + 520, 2, [(.read, p.sp - 32, 8)]⟩,
   ⟨p.entry + 522, 2, [(.read, p.sp - 24, 8)]⟩,
   ⟨p.entry + 524, 1, [(.read, p.sp - 16, 8)]⟩,
   ⟨p.entry + 525, 1, [(.read, p.sp - 8, 8)]⟩,
   ⟨p.entry + 526, 1, [(.read, p.sp, 8)]⟩]

structure Restoring (a : Invocation os) (s t : Cpu) (off gap : Nat) (regs : List GPR) : Prop where
  atPC : At a t off
  memory : t.mem = s.mem
  stack : t.regs.rsp = (buffers a).sp - BitVec.ofNat 64 gap
  status : t.regs.rax = s.regs.rax
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : ∀ j ∈ regs, t.regs.get j = a.initial.regs.get j

theorem unframe (e : Loaded load a) (c : Epilogue a m s)
    (pc : s.rip = (buffers a).entry + 512) :
    ∃ t, Runs a [⟨(buffers a).entry + 512,4,[]⟩] s t ∧ Restoring a s t 516 48 [] := by
  have h : At a s 512 := c.atPC pc
  refine ⟨op4883c448 s,?_,⟨?_,h.live,h.frame⟩,rfl,?_,rfl,rfl,by simp⟩
  · have r := site126 e h
    simp only [observe,pc] at r
    exact r
  · change s.rip + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · change s.regs.rsp + 72 = _
    rw [c.sp,frameBase]
    bv_omega

theorem pop0 (e : Loaded load a) (c : Epilogue a m s)
    (h : Restoring a s t 516 48 []) :
    ∃ u, Runs a [⟨(buffers a).entry + 516,2,[(.read,(buffers a).sp - 48,8)]⟩] t u ∧
      Restoring a s u 518 40 [.r15] := by
  have val : t.mem.readSize .q t.regs.rsp = a.initial.regs.r15 := by
    rw [h.memory]
    exact restore_word e c 0 (by simp [saved]) t.regs.rsp (by
      rw [h.stack,saveBase,frameBase]
      bv_omega)
  refine ⟨op415f t,?_,⟨?_,h.atPC.live,h.atPC.frame⟩,h.memory,?_,h.status,h.ambient,?_⟩
  · have r := site127 e h.atPC
    simp only [observe,h.atPC.pc,h.stack] at r
    exact r
  · change t.rip + 2 = _
    rw [h.atPC.pc,BitVec.add_assoc]
    rfl
  · change t.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl
    · exact val

theorem pop1 (e : Loaded load a) (c : Epilogue a m s)
    (h : Restoring a s t 518 40 [.r15]) :
    ∃ u, Runs a [⟨(buffers a).entry + 518,2,[(.read,(buffers a).sp - 40,8)]⟩] t u ∧
      Restoring a s u 520 32 [.r14,.r15] := by
  have val : t.mem.readSize .q t.regs.rsp = a.initial.regs.r14 := by
    rw [h.memory]
    exact restore_word e c 1 (by simp [saved]) t.regs.rsp (by
      rw [h.stack,saveBase,frameBase]
      bv_omega)
  refine ⟨op415e t,?_,⟨?_,h.atPC.live,h.atPC.frame⟩,h.memory,?_,h.status,h.ambient,?_⟩
  · have r := site128 e h.atPC
    simp only [observe,h.atPC.pc,h.stack] at r
    exact r
  · change t.rip + 2 = _
    rw [h.atPC.pc,BitVec.add_assoc]
    rfl
  · change t.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · exact val
    · exact h.kept .r15 (by simp)

theorem pop2 (e : Loaded load a) (c : Epilogue a m s)
    (h : Restoring a s t 520 32 [.r14,.r15]) :
    ∃ u, Runs a [⟨(buffers a).entry + 520,2,[(.read,(buffers a).sp - 32,8)]⟩] t u ∧
      Restoring a s u 522 24 [.r13,.r14,.r15] := by
  have val : t.mem.readSize .q t.regs.rsp = a.initial.regs.r13 := by
    rw [h.memory]
    exact restore_word e c 2 (by simp [saved]) t.regs.rsp (by
      rw [h.stack,saveBase,frameBase]
      bv_omega)
  refine ⟨op415d t,?_,⟨?_,h.atPC.live,h.atPC.frame⟩,h.memory,?_,h.status,h.ambient,?_⟩
  · have r := site129 e h.atPC
    simp only [observe,h.atPC.pc,h.stack] at r
    exact r
  · change t.rip + 2 = _
    rw [h.atPC.pc,BitVec.add_assoc]
    rfl
  · change t.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    · exact val
    · exact h.kept .r14 (by simp)
    · exact h.kept .r15 (by simp)

theorem pop3 (e : Loaded load a) (c : Epilogue a m s)
    (h : Restoring a s t 522 24 [.r13,.r14,.r15]) :
    ∃ u, Runs a [⟨(buffers a).entry + 522,2,[(.read,(buffers a).sp - 24,8)]⟩] t u ∧
      Restoring a s u 524 16 [.r12,.r13,.r14,.r15] := by
  have val : t.mem.readSize .q t.regs.rsp = a.initial.regs.r12 := by
    rw [h.memory]
    exact restore_word e c 3 (by simp [saved]) t.regs.rsp (by
      rw [h.stack,saveBase,frameBase]
      bv_omega)
  refine ⟨op415c t,?_,⟨?_,h.atPC.live,h.atPC.frame⟩,h.memory,?_,h.status,h.ambient,?_⟩
  · have r := site130 e h.atPC
    simp only [observe,h.atPC.pc,h.stack] at r
    exact r
  · change t.rip + 2 = _
    rw [h.atPC.pc,BitVec.add_assoc]
    rfl
  · change t.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl
    · exact val
    · exact h.kept .r13 (by simp)
    · exact h.kept .r14 (by simp)
    · exact h.kept .r15 (by simp)

theorem pop4 (e : Loaded load a) (c : Epilogue a m s)
    (h : Restoring a s t 524 16 [.r12,.r13,.r14,.r15]) :
    ∃ u, Runs a [⟨(buffers a).entry + 524,1,[(.read,(buffers a).sp - 16,8)]⟩] t u ∧
      Restoring a s u 525 8 [.rbp,.r12,.r13,.r14,.r15] := by
  have val : t.mem.readSize .q t.regs.rsp = a.initial.regs.rbp := by
    rw [h.memory]
    exact restore_word e c 4 (by simp [saved]) t.regs.rsp (by
      rw [h.stack,saveBase,frameBase]
      bv_omega)
  refine ⟨op5d t,?_,⟨?_,h.atPC.live,h.atPC.frame⟩,h.memory,?_,h.status,h.ambient,?_⟩
  · have r := site131 e h.atPC
    simp only [observe,h.atPC.pc,h.stack] at r
    exact r
  · change t.rip + 1 = _
    rw [h.atPC.pc,BitVec.add_assoc]
    rfl
  · change t.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact val
    · exact h.kept .r12 (by simp)
    · exact h.kept .r13 (by simp)
    · exact h.kept .r14 (by simp)
    · exact h.kept .r15 (by simp)

theorem pop5 (e : Loaded load a) (c : Epilogue a m s)
    (h : Restoring a s t 525 8 [.rbp,.r12,.r13,.r14,.r15]) :
    ∃ u, Runs a [⟨(buffers a).entry + 525,1,[(.read,(buffers a).sp - 8,8)]⟩] t u ∧
      Restoring a s u 526 0 [.rbx,.rbp,.r12,.r13,.r14,.r15] := by
  have val : t.mem.readSize .q t.regs.rsp = a.initial.regs.rbx := by
    rw [h.memory]
    exact restore_word e c 5 (by simp [saved]) t.regs.rsp (by
      rw [h.stack,saveBase,frameBase]
      bv_omega)
  refine ⟨op5b t,?_,⟨?_,h.atPC.live,h.atPC.frame⟩,h.memory,?_,h.status,h.ambient,?_⟩
  · have r := site132 e h.atPC
    simp only [observe,h.atPC.pc,h.stack] at r
    exact r
  · change t.rip + 1 = _
    rw [h.atPC.pc,BitVec.add_assoc]
    rfl
  · change t.regs.rsp + 8 = _
    rw [h.stack]
    bv_omega
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl
    · exact val
    · exact h.kept .rbp (by simp)
    · exact h.kept .r12 (by simp)
    · exact h.kept .r13 (by simp)
    · exact h.kept .r14 (by simp)
    · exact h.kept .r15 (by simp)

theorem finishReturn (e : Loaded load a) (c : Epilogue a m s)
    (h : Restoring a s t 526 0 [.rbx,.rbp,.r12,.r13,.r14,.r15]) {code : Address} (result : s.regs.rax = code) :
    ∃ u, Runs a [⟨(buffers a).entry + 526,1,[(.read,(buffers a).sp,8)]⟩] t u ∧
      Done code a m u ∧ bytes u.mem = bytes s.mem := by
  have sp : t.regs.rsp = (buffers a).sp := by simpa using h.stack
  have ret : t.mem.readSize .q t.regs.rsp = (buffers a).ret := by
    rw [sp]
    exact caller_return e h.atPC.frame
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      (opc3 t).regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.kept .rbx (by simp)
    · exact h.kept .rbp (by simp)
    · exact h.kept .r12 (by simp)
    · exact h.kept .r13 (by simp)
    · exact h.kept .r14 (by simp)
    · exact h.kept .r15 (by simp)
  have stack : (opc3 t).regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp
  refine ⟨opc3 t,?_,restored e c h.memory (h.atPC.live.trans c.live.symm)
    ret (h.status.trans result) stack h.ambient registers,congrArg bytes h.memory⟩
  have r := site133 e h.atPC (by rw [ret]; exact e.canonicalReturn)
  simp only [observe,h.atPC.pc,sp] at r
  exact r

theorem restore_exit {code : Address} (e : Loaded load a) (c : Epilogue a m s)
    (pc : s.rip = (buffers a).entry + 512) (result : s.regs.rax = code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes t.mem = bytes s.mem := by
  obtain ⟨u0,r0,h0⟩ := unframe e c pc
  obtain ⟨u1,r1,h1⟩ := pop0 e c h0
  obtain ⟨u2,r2,h2⟩ := pop1 e c h1
  obtain ⟨u3,r3,h3⟩ := pop2 e c h2
  obtain ⟨u4,r4,h4⟩ := pop3 e c h3
  obtain ⟨u5,r5,h5⟩ := pop4 e c h4
  obtain ⟨u6,r6,h6⟩ := pop5 e c h5
  obtain ⟨u7,r7,done,mem⟩ := finishReturn e c h6 result
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append
    (r5.append (r6.append r7)))))),done,mem⟩

end Quic.OnLossTimer.X86_64
