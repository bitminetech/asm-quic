import Proofs.QuicConnFreeX86Restore
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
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

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 338) (zero : s.regs.rax = 0) :
    ∃ t, Runs a ((epilogue (buffers a) a.input.layout).drop 5) s t ∧ Done a m t := by
  let u76 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp+72}, flags := Flags.add .q s.regs.rsp 72 s.flags, rip := s.rip+4}
  have p75 : At a s 338 := c.atPC pc
  have r75 := site75 e p75
  let u77 : Cpu := {u76 with regs := {u76.regs with rsp := u76.regs.rsp+8, r15 := u76.mem.readSize .q u76.regs.rsp}, rip := u76.rip+2}
  have p76 : At a u76 342 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  have sp76 : u76.regs.rsp = (buffers a).sp - 48 := by
    change s.regs.rsp + 72 = _
    rw [c.sp]
    unfold frameBase; bv_omega
  have w0 := restore_word e c 0 (by simp [saved]) u76.regs.rsp (by
    rw [sp76]
    unfold saveBase frameBase
    bv_omega)
  have r76 := site76 e p76
  let u78 : Cpu := {u77 with regs := {u77.regs with rsp := u77.regs.rsp+8, r14 := u77.mem.readSize .q u77.regs.rsp}, rip := u77.rip+2}
  have p77 : At a u77 344 := by
    refine ⟨?_,c.live,c.frame⟩
    change u76.rip + 2 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have sp77 : u77.regs.rsp = (buffers a).sp - 40 := by
    change u76.regs.rsp + 8 = _
    rw [sp76]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u77.regs.rsp (by
    rw [sp77]
    unfold saveBase frameBase
    bv_omega)
  have r77 := site77 e p77
  let u79 : Cpu := {u78 with regs := {u78.regs with rsp := u78.regs.rsp+8, r13 := u78.mem.readSize .q u78.regs.rsp}, rip := u78.rip+2}
  have p78 : At a u78 346 := by
    refine ⟨?_,c.live,c.frame⟩
    change u77.rip + 2 = _
    rw [p77.pc,BitVec.add_assoc]
    rfl
  have sp78 : u78.regs.rsp = (buffers a).sp - 32 := by
    change u77.regs.rsp + 8 = _
    rw [sp77]
    bv_omega
  have w2 := restore_word e c 2 (by simp [saved]) u78.regs.rsp (by
    rw [sp78]
    unfold saveBase frameBase
    bv_omega)
  have r78 := site78 e p78
  let u80 : Cpu := {u79 with regs := {u79.regs with rsp := u79.regs.rsp+8, r12 := u79.mem.readSize .q u79.regs.rsp}, rip := u79.rip+2}
  have p79 : At a u79 348 := by
    refine ⟨?_,c.live,c.frame⟩
    change u78.rip + 2 = _
    rw [p78.pc,BitVec.add_assoc]
    rfl
  have sp79 : u79.regs.rsp = (buffers a).sp - 24 := by
    change u78.regs.rsp + 8 = _
    rw [sp78]
    bv_omega
  have w3 := restore_word e c 3 (by simp [saved]) u79.regs.rsp (by
    rw [sp79]
    unfold saveBase frameBase
    bv_omega)
  have r79 := site79 e p79
  let u81 : Cpu := {u80 with regs := {u80.regs with rsp := u80.regs.rsp+8, rbp := u80.mem.readSize .q u80.regs.rsp}, rip := u80.rip+1}
  have p80 : At a u80 350 := by
    refine ⟨?_,c.live,c.frame⟩
    change u79.rip + 2 = _
    rw [p79.pc,BitVec.add_assoc]
    rfl
  have sp80 : u80.regs.rsp = (buffers a).sp - 16 := by
    change u79.regs.rsp + 8 = _
    rw [sp79]
    bv_omega
  have w4 := restore_word e c 4 (by simp [saved]) u80.regs.rsp (by
    rw [sp80]
    unfold saveBase frameBase
    bv_omega)
  have r80 := site80 e p80
  let u82 : Cpu := {u81 with regs := {u81.regs with rsp := u81.regs.rsp+8, rbx := u81.mem.readSize .q u81.regs.rsp}, rip := u81.rip+1}
  have p81 : At a u81 351 := by
    refine ⟨?_,c.live,c.frame⟩
    change u80.rip + 1 = _
    rw [p80.pc,BitVec.add_assoc]
    rfl
  have sp81 : u81.regs.rsp = (buffers a).sp - 8 := by
    change u80.regs.rsp + 8 = _
    rw [sp80]
    bv_omega
  have w5 := restore_word e c 5 (by simp [saved]) u81.regs.rsp (by
    rw [sp81]
    unfold saveBase frameBase
    bv_omega)
  have r81 := site81 e p81
  let u83 : Cpu := {u82 with regs := {u82.regs with rsp := u82.regs.rsp+8}, rip := u82.mem.readSize .q u82.regs.rsp}
  have p82 : At a u82 352 := by
    refine ⟨?_,c.live,c.frame⟩
    change u81.rip + 1 = _
    rw [p81.pc,BitVec.add_assoc]
    rfl
  have sp82 : u82.regs.rsp = (buffers a).sp := by
    change u81.regs.rsp + 8 = _
    rw [sp81]
    bv_omega
  have ret : u82.mem.readSize .q u82.regs.rsp = (buffers a).ret := by
    rw [sp82]
    exact caller_return e c.frame
  have r82 := site82 e p82 (by rw [ret,e.returning]; exact e.canonicalReturn)
  have path := (((((((r75.append r76).append r77).append r78).append r79).append r80).append r81).append r82)
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u83.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w5
    · exact w4
    · exact w3
    · exact w2
    · exact w1
    · exact w0
  have stack : u83.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp82
  refine ⟨u83,?_,restored e c rfl rfl ret zero stack rfl registers⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p75.pc,p76.pc,p77.pc,p78.pc,p79.pc,p80.pc,p81.pc,p82.pc,
    sp76,sp77,sp78,sp79,sp80,sp81,sp82] at path
  exact path

end Quic.ConnFree.X86_64
