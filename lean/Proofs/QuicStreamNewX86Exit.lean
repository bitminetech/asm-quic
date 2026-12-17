import Proofs.QuicStreamNewX86Restore
import Proofs.QuicStreamNewProgress

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 255, 4, []⟩,
   ⟨p.entry + 259, 2, [(.read, p.sp - 48, 8)]⟩,
   ⟨p.entry + 261, 2, [(.read, p.sp - 40, 8)]⟩,
   ⟨p.entry + 263, 2, [(.read, p.sp - 32, 8)]⟩,
   ⟨p.entry + 265, 2, [(.read, p.sp - 24, 8)]⟩,
   ⟨p.entry + 267, 1, [(.read, p.sp - 16, 8)]⟩,
   ⟨p.entry + 268, 1, [(.read, p.sp - 8, 8)]⟩,
   ⟨p.entry + 269, 1, [(.read, p.sp, 8)]⟩]

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 255) (result : s.regs.rax = StreamNew.status a.input.layout (original a)) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done a m t := by
  let u59 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp+56}, flags := Flags.add .q s.regs.rsp 56 s.flags, rip := s.rip+4}
  have p58 : At a s 255 := c.atPC pc
  have r58 := site58 e p58
  let u60 : Cpu := {u59 with regs := {u59.regs with rsp := u59.regs.rsp+8, r15 := u59.mem.readSize .q u59.regs.rsp}, rip := u59.rip+2}
  have p59 : At a u59 259 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have sp59 : u59.regs.rsp = (buffers a).sp - 48 := by
    change s.regs.rsp + 56 = _
    rw [c.sp]
    unfold frameBase; bv_omega
  have w0 := restore_word e c 0 (by simp [saved]) u59.regs.rsp (by
    rw [sp59]
    unfold saveBase frameBase
    bv_omega)
  have r59 := site59 e p59
  let u61 : Cpu := {u60 with regs := {u60.regs with rsp := u60.regs.rsp+8, r14 := u60.mem.readSize .q u60.regs.rsp}, rip := u60.rip+2}
  have p60 : At a u60 261 := by
    refine ⟨?_,c.live,c.frame⟩
    change u59.rip + 2 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  have sp60 : u60.regs.rsp = (buffers a).sp - 40 := by
    change u59.regs.rsp + 8 = _
    rw [sp59]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u60.regs.rsp (by
    rw [sp60]
    unfold saveBase frameBase
    bv_omega)
  have r60 := site60 e p60
  let u62 : Cpu := {u61 with regs := {u61.regs with rsp := u61.regs.rsp+8, r13 := u61.mem.readSize .q u61.regs.rsp}, rip := u61.rip+2}
  have p61 : At a u61 263 := by
    refine ⟨?_,c.live,c.frame⟩
    change u60.rip + 2 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have sp61 : u61.regs.rsp = (buffers a).sp - 32 := by
    change u60.regs.rsp + 8 = _
    rw [sp60]
    bv_omega
  have w2 := restore_word e c 2 (by simp [saved]) u61.regs.rsp (by
    rw [sp61]
    unfold saveBase frameBase
    bv_omega)
  have r61 := site61 e p61
  let u63 : Cpu := {u62 with regs := {u62.regs with rsp := u62.regs.rsp+8, r12 := u62.mem.readSize .q u62.regs.rsp}, rip := u62.rip+2}
  have p62 : At a u62 265 := by
    refine ⟨?_,c.live,c.frame⟩
    change u61.rip + 2 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have sp62 : u62.regs.rsp = (buffers a).sp - 24 := by
    change u61.regs.rsp + 8 = _
    rw [sp61]
    bv_omega
  have w3 := restore_word e c 3 (by simp [saved]) u62.regs.rsp (by
    rw [sp62]
    unfold saveBase frameBase
    bv_omega)
  have r62 := site62 e p62
  let u64 : Cpu := {u63 with regs := {u63.regs with rsp := u63.regs.rsp+8, rbp := u63.mem.readSize .q u63.regs.rsp}, rip := u63.rip+1}
  have p63 : At a u63 267 := by
    refine ⟨?_,c.live,c.frame⟩
    change u62.rip + 2 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have sp63 : u63.regs.rsp = (buffers a).sp - 16 := by
    change u62.regs.rsp + 8 = _
    rw [sp62]
    bv_omega
  have w4 := restore_word e c 4 (by simp [saved]) u63.regs.rsp (by
    rw [sp63]
    unfold saveBase frameBase
    bv_omega)
  have r63 := site63 e p63
  let u65 : Cpu := {u64 with regs := {u64.regs with rsp := u64.regs.rsp+8, rbx := u64.mem.readSize .q u64.regs.rsp}, rip := u64.rip+1}
  have p64 : At a u64 268 := by
    refine ⟨?_,c.live,c.frame⟩
    change u63.rip + 1 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have sp64 : u64.regs.rsp = (buffers a).sp - 8 := by
    change u63.regs.rsp + 8 = _
    rw [sp63]
    bv_omega
  have w5 := restore_word e c 5 (by simp [saved]) u64.regs.rsp (by
    rw [sp64]
    unfold saveBase frameBase
    bv_omega)
  have r64 := site64 e p64
  let u66 : Cpu := {u65 with regs := {u65.regs with rsp := u65.regs.rsp+8}, rip := u65.mem.readSize .q u65.regs.rsp}
  have p65 : At a u65 269 := by
    refine ⟨?_,c.live,c.frame⟩
    change u64.rip + 1 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have sp65 : u65.regs.rsp = (buffers a).sp := by
    change u64.regs.rsp + 8 = _
    rw [sp64]
    bv_omega
  have ret : u65.mem.readSize .q u65.regs.rsp = (buffers a).ret := by
    rw [sp65]
    exact caller_return e c.frame
  have r65 := site65 e p65 (by rw [ret,e.returning]; exact e.canonicalReturn)
  have path := (((((((r58.append r59).append r60).append r61).append r62).append r63).append r64).append r65)
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u66.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w5
    · exact w4
    · exact w3
    · exact w2
    · exact w1
    · exact w0
  have stack : u66.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp65
  refine ⟨u66,?_,restored e c rfl rfl ret result stack rfl registers⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p58.pc,p59.pc,p60.pc,p61.pc,p62.pc,p63.pc,p64.pc,p65.pc,
    sp59,sp60,sp61,sp62,sp63,sp64,sp65] at path
  exact path

end Quic.StreamNew.X86_64
