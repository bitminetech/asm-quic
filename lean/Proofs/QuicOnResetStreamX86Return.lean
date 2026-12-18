import Proofs.QuicOnResetStreamX86Restore

namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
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
  [⟨p.entry + 149, 2, [(.read, p.sp - 24, 8)]⟩,
   ⟨p.entry + 151, 1, [(.read, p.sp - 16, 8)]⟩,
   ⟨p.entry + 152, 1, [(.read, p.sp - 8, 8)]⟩,
   ⟨p.entry + 153, 1, [(.read, p.sp, 8)]⟩]

theorem restore_exit {code : Address} (e : Loaded load a) (c : Epilogue a m s) (pc : s.rip = (buffers a).entry + 149) (result : s.regs.rax = code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes t.mem = bytes s.mem := by
  have p64 : At a s 149 := c.atPC pc
  let u65 := op415c s
  have sp64 : s.regs.rsp = (buffers a).sp - 24 := c.sp
  have w0 := restore_word e c 0 (by simp [saved]) s.regs.rsp (by
    rw [sp64]
    unfold saveBase frameBase
    bv_omega)
  have r64 := site38 e p64
  let u66 : Cpu := {u65 with regs := {u65.regs with rsp := u65.regs.rsp+8, rbp := u65.mem.readSize .q u65.regs.rsp}, rip := u65.rip+1}
  have p65 : At a u65 151 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have sp65 : u65.regs.rsp = (buffers a).sp - 16 := by
    change s.regs.rsp + 8 = _
    rw [sp64]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u65.regs.rsp (by
    rw [sp65]
    unfold saveBase frameBase
    bv_omega)
  have r65 := site39 e p65
  let u67 : Cpu := {u66 with regs := {u66.regs with rsp := u66.regs.rsp+8, rbx := u66.mem.readSize .q u66.regs.rsp}, rip := u66.rip+1}
  have p66 : At a u66 152 := by
    refine ⟨?_,c.live,c.frame⟩
    change u65.rip + 1 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  have sp66 : u66.regs.rsp = (buffers a).sp - 8 := by
    change u65.regs.rsp + 8 = _
    rw [sp65]
    bv_omega
  have w2 := restore_word e c 2 (by simp [saved]) u66.regs.rsp (by
    rw [sp66]
    unfold saveBase frameBase
    bv_omega)
  have r66 := site40 e p66
  let u68 : Cpu := {u67 with regs := {u67.regs with rsp := u67.regs.rsp+8}, rip := u67.mem.readSize .q u67.regs.rsp}
  have p67 : At a u67 153 := by
    refine ⟨?_,c.live,c.frame⟩
    change u66.rip + 1 = _
    rw [p66.pc,BitVec.add_assoc]
    rfl
  have sp67 : u67.regs.rsp = (buffers a).sp := by
    change u66.regs.rsp + 8 = _
    rw [sp66]
    bv_omega
  have ret : u67.mem.readSize .q u67.regs.rsp = (buffers a).ret := by
    rw [sp67]
    exact caller_return e c.frame
  have r67 := site41 e p67 (by rw [ret]; exact e.canonicalReturn)
  have path := (((r64.append r65).append r66).append r67)
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u68.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w2
    · exact w1
    · exact w0
    · exact c.r13
    · exact c.r14
    · exact c.r15
  have stack : u68.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp67
  refine ⟨u68,?_,restored e c rfl rfl ret result stack rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p64.pc,p65.pc,p66.pc,p67.pc,
    sp64,sp65,sp66,sp67] at path
  exact path


end Quic.OnResetStream.X86_64
