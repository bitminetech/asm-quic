import Proofs.QuicRecordSentX86Restore

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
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
  [⟨p.entry + 265, 4, []⟩,
   ⟨p.entry + 269, 2, [(.read,p.sp-32,8)]⟩,
   ⟨p.entry + 271, 2, [(.read,p.sp-24,8)]⟩,
   ⟨p.entry + 273, 1, [(.read,p.sp-16,8)]⟩,
   ⟨p.entry + 274, 1, [(.read,p.sp-8,8)]⟩,
   ⟨p.entry + 275, 1, [(.read,p.sp,8)]⟩]

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 265)
    (result : s.regs.rax = 0) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done a m t ∧ bytes t.mem = bytes s.mem := by
  have p60 : At a s 265 := c.atPC pc
  let u61 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}
  have r60 : Runs a _ s u61 := site60 e p60
  let u62 : Cpu := {u61 with regs := {u61.regs with rsp := u61.regs.rsp+8, r13 := u61.mem.readSize .q u61.regs.rsp}, rip := u61.rip+2}
  have p61 : At a u61 269 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have sp69 : u61.regs.rsp = (buffers a).sp - 32 := by
    change s.regs.rsp + 40 = _
    rw [c.sp]
    unfold frameBase; bv_omega
  have w0 := restore_word e c 0 (by simp [saved]) u61.regs.rsp (by
    rw [sp69]; unfold saveBase frameBase; bv_omega)
  have r61 : Runs a _ u61 u62 := site61 e p61
  let u63 : Cpu := {u62 with regs := {u62.regs with rsp := u62.regs.rsp+8, r12 := u62.mem.readSize .q u62.regs.rsp}, rip := u62.rip+2}
  have p62 : At a u62 271 := by
    refine ⟨?_,c.live,c.frame⟩
    change u61.rip + 2 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have sp70 : u62.regs.rsp = (buffers a).sp - 24 := by
    change u61.regs.rsp + 8 = _
    rw [sp69]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u62.regs.rsp (by
    rw [sp70]; unfold saveBase frameBase; bv_omega)
  have r62 : Runs a _ u62 u63 := site62 e p62
  let u64 : Cpu := {u63 with regs := {u63.regs with rsp := u63.regs.rsp+8, rbp := u63.mem.readSize .q u63.regs.rsp}, rip := u63.rip+1}
  have p63 : At a u63 273 := by
    refine ⟨?_,c.live,c.frame⟩
    change u62.rip + 2 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have sp71 : u63.regs.rsp = (buffers a).sp - 16 := by
    change u62.regs.rsp + 8 = _
    rw [sp70]
    bv_omega
  have w2 := restore_word e c 2 (by simp [saved]) u63.regs.rsp (by
    rw [sp71]; unfold saveBase frameBase; bv_omega)
  have r63 : Runs a _ u63 u64 := site63 e p63
  let u65 : Cpu := {u64 with regs := {u64.regs with rsp := u64.regs.rsp+8, rbx := u64.mem.readSize .q u64.regs.rsp}, rip := u64.rip+1}
  have p64 : At a u64 274 := by
    refine ⟨?_,c.live,c.frame⟩
    change u63.rip + 1 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have sp72 : u64.regs.rsp = (buffers a).sp - 8 := by
    change u63.regs.rsp + 8 = _
    rw [sp71]
    bv_omega
  have w3 := restore_word e c 3 (by simp [saved]) u64.regs.rsp (by
    rw [sp72]; unfold saveBase frameBase; bv_omega)
  have r64 : Runs a _ u64 u65 := site64 e p64
  let u66 : Cpu := {u65 with regs := {u65.regs with rsp := u65.regs.rsp+8}, rip := u65.mem.readSize .q u65.regs.rsp}
  have p65 : At a u65 275 := by
    refine ⟨?_,c.live,c.frame⟩
    change u64.rip + 1 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have sp73 : u65.regs.rsp = (buffers a).sp := by
    change u64.regs.rsp + 8 = _
    rw [sp72]
    bv_omega
  have ret : u65.mem.readSize .q u65.regs.rsp = (buffers a).ret := by
    rw [sp73]; exact caller_return e c.frame
  have r65 : Runs a _ u65 u66 := site65 e p65 (by rw [ret];exact e.canonicalReturn)
  have path := ((((r60.append r61).append r62).append r63).append r64).append r65
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u66.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w3
    · exact w2
    · exact w1
    · exact w0
    · exact c.reserved.1
    · exact c.reserved.2
  have stack : u66.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp73
  refine ⟨u66,?_,restored e c rfl rfl ret result stack rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p60.pc,p61.pc,p62.pc,p63.pc,p64.pc,p65.pc,sp69,sp70,sp71,sp72,sp73] at path
  exact path

end Quic.RecordSent.X86_64
