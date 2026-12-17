import Proofs.QuicOnOpenStreamX86Restore

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

set_option linter.unusedSimpArgs false
set_option maxRecDepth 50000

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 181, 4, []⟩,
   ⟨p.entry + 185, 1, [(.read,p.sp-16,8)]⟩,
   ⟨p.entry + 186, 1, [(.read,p.sp-8,8)]⟩,
   ⟨p.entry + 187, 1, [(.read,p.sp,8)]⟩]

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 181) (result : s.regs.rax = a.x.status) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done a m t ∧ bytes t.mem = bytes s.mem := by
  have p47 : At a s 181 := c.atPC pc
  let u48 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp+72}, flags := Flags.add .q s.regs.rsp 72 s.flags, rip := s.rip+4}
  have r47 := site47 e p47
  have p48 : At a u48 185 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have sp48 : u48.regs.rsp = (buffers a).sp - 16 := by
    change s.regs.rsp + 72 = _
    rw [c.sp]
    unfold frameBase; bv_omega
  have w0 := restore_word e c 0 (by simp [saved]) u48.regs.rsp (by
    rw [sp48]
    unfold saveBase frameBase
    bv_omega)
  let u49 : Cpu := {u48 with regs := {u48.regs with rsp := u48.regs.rsp+8, rbp := u48.mem.readSize .q u48.regs.rsp}, rip := u48.rip+1}
  have r48 := site48 e p48
  let u50 : Cpu := {u49 with regs := {u49.regs with rsp := u49.regs.rsp+8, rbx := u49.mem.readSize .q u49.regs.rsp}, rip := u49.rip+1}
  have p49 : At a u49 186 := by
    refine ⟨?_,c.live,c.frame⟩
    change u48.rip + 1 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have sp49 : u49.regs.rsp = (buffers a).sp - 8 := by
    change u48.regs.rsp + 8 = _
    rw [sp48]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u49.regs.rsp (by
    rw [sp49]
    unfold saveBase frameBase
    bv_omega)
  have r49 := site49 e p49
  let u51 : Cpu := {u50 with regs := {u50.regs with rsp := u50.regs.rsp+8}, rip := u50.mem.readSize .q u50.regs.rsp}
  have p50 : At a u50 187 := by
    refine ⟨?_,c.live,c.frame⟩
    change u49.rip + 1 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have sp50 : u50.regs.rsp = (buffers a).sp := by
    change u49.regs.rsp + 8 = _
    rw [sp49]
    bv_omega
  have ret : u50.mem.readSize .q u50.regs.rsp = (buffers a).ret := by
    rw [sp50]
    exact caller_return e c.frame
  have r50 := site50 e p50 (by rw [ret]; exact e.canonicalReturn)
  have path := (((r47.append r48).append r49).append r50)
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u51.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w1
    · exact w0
    · exact c.reserved.1
    · exact c.reserved.2.1
    · exact c.reserved.2.2.1
    · exact c.reserved.2.2.2
  have stack : u51.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp50
  refine ⟨u51,?_,restored e c rfl rfl ret result stack rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p47.pc,p48.pc,p49.pc,p50.pc,sp48,sp49,sp50] at path
  exact path

end Quic.OnOpenStream.X86_64
