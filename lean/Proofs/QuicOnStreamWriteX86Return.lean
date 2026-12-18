import Proofs.QuicOnStreamWriteX86Restore

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 520000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

set_option linter.unusedSimpArgs false
set_option maxRecDepth 50000

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 279, 4, []⟩,
   ⟨p.entry + 283, 2, [(.read,p.sp-32,8)]⟩,
   ⟨p.entry + 285, 2, [(.read,p.sp-24,8)]⟩,
   ⟨p.entry + 287, 1, [(.read,p.sp-16,8)]⟩,
   ⟨p.entry + 288, 1, [(.read,p.sp-8,8)]⟩,
   ⟨p.entry + 289, 1, [(.read,p.sp,8)]⟩]

theorem restore_exit (e : Loaded load a) (c : Restorable a m s) (pc : s.rip = (buffers a).entry + 279)
    (result : s.regs.rax = OnStreamWrite.status) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done a m t ∧ bytes t.mem = bytes s.mem := by
  have p68 : At a s 279 := c.atPC pc
  let u69 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}
  have r68 : Runs a _ s u69 := site68 e p68
  let u70 : Cpu := {u69 with regs := {u69.regs with rsp := u69.regs.rsp+8, r13 := u69.mem.readSize .q u69.regs.rsp}, rip := u69.rip+2}
  have p69 : At a u69 283 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  have sp69 : u69.regs.rsp = (buffers a).sp - 32 := by
    change s.regs.rsp + 40 = _
    rw [c.sp]
    unfold frameBase; bv_omega
  have w0 := restore_word e c 0 (by simp [saved]) u69.regs.rsp (by
    rw [sp69]; unfold saveBase frameBase; bv_omega)
  have r69 : Runs a _ u69 u70 := site69 e p69
  let u71 : Cpu := {u70 with regs := {u70.regs with rsp := u70.regs.rsp+8, r12 := u70.mem.readSize .q u70.regs.rsp}, rip := u70.rip+2}
  have p70 : At a u70 285 := by
    refine ⟨?_,c.live,c.frame⟩
    change u69.rip + 2 = _
    rw [p69.pc,BitVec.add_assoc]
    rfl
  have sp70 : u70.regs.rsp = (buffers a).sp - 24 := by
    change u69.regs.rsp + 8 = _
    rw [sp69]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u70.regs.rsp (by
    rw [sp70]; unfold saveBase frameBase; bv_omega)
  have r70 : Runs a _ u70 u71 := site70 e p70
  let u72 : Cpu := {u71 with regs := {u71.regs with rsp := u71.regs.rsp+8, rbp := u71.mem.readSize .q u71.regs.rsp}, rip := u71.rip+1}
  have p71 : At a u71 287 := by
    refine ⟨?_,c.live,c.frame⟩
    change u70.rip + 2 = _
    rw [p70.pc,BitVec.add_assoc]
    rfl
  have sp71 : u71.regs.rsp = (buffers a).sp - 16 := by
    change u70.regs.rsp + 8 = _
    rw [sp70]
    bv_omega
  have w2 := restore_word e c 2 (by simp [saved]) u71.regs.rsp (by
    rw [sp71]; unfold saveBase frameBase; bv_omega)
  have r71 : Runs a _ u71 u72 := site71 e p71
  let u73 : Cpu := {u72 with regs := {u72.regs with rsp := u72.regs.rsp+8, rbx := u72.mem.readSize .q u72.regs.rsp}, rip := u72.rip+1}
  have p72 : At a u72 288 := by
    refine ⟨?_,c.live,c.frame⟩
    change u71.rip + 1 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  have sp72 : u72.regs.rsp = (buffers a).sp - 8 := by
    change u71.regs.rsp + 8 = _
    rw [sp71]
    bv_omega
  have w3 := restore_word e c 3 (by simp [saved]) u72.regs.rsp (by
    rw [sp72]; unfold saveBase frameBase; bv_omega)
  have r72 : Runs a _ u72 u73 := site72 e p72
  let u74 : Cpu := {u73 with regs := {u73.regs with rsp := u73.regs.rsp+8}, rip := u73.mem.readSize .q u73.regs.rsp}
  have p73 : At a u73 289 := by
    refine ⟨?_,c.live,c.frame⟩
    change u72.rip + 1 = _
    rw [p72.pc,BitVec.add_assoc]
    rfl
  have sp73 : u73.regs.rsp = (buffers a).sp := by
    change u72.regs.rsp + 8 = _
    rw [sp72]
    bv_omega
  have ret : u73.mem.readSize .q u73.regs.rsp = (buffers a).ret := by
    rw [sp73]; exact caller_return e c.frame
  have r73 : Runs a _ u73 u74 := site73 e p73 (by rw [ret];exact e.canonicalReturn)
  have path := ((((r68.append r69).append r70).append r71).append r72).append r73
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u74.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w3
    · exact w2
    · exact w1
    · exact w0
    · exact c.reserved.1
    · exact c.reserved.2
  have stack : u74.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp73
  refine ⟨u74,?_,restored e c rfl rfl ret result stack rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p68.pc,p69.pc,p70.pc,p71.pc,p72.pc,p73.pc,sp69,sp70,sp71,sp72,sp73] at path
  exact path

end Quic.OnStreamWrite.X86_64
