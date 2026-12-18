import Proofs.QuicPeerStreamX86Restore

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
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
  [⟨p.entry + 227, 4, []⟩,
   ⟨p.entry + 231, 2, [(.read, p.sp - 48, 8)]⟩,
   ⟨p.entry + 233, 2, [(.read, p.sp - 40, 8)]⟩,
   ⟨p.entry + 235, 2, [(.read, p.sp - 32, 8)]⟩,
   ⟨p.entry + 237, 2, [(.read, p.sp - 24, 8)]⟩,
   ⟨p.entry + 239, 1, [(.read, p.sp - 16, 8)]⟩,
   ⟨p.entry + 240, 1, [(.read, p.sp - 8, 8)]⟩,
   ⟨p.entry + 241, 1, [(.read, p.sp, 8)]⟩]

theorem restore_exit {code : Address} (e : Loaded load a) (c : Epilogue a m s) (pc : s.rip = (buffers a).entry + 227) (result : s.regs.rax = code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes t.mem = bytes s.mem := by
  let u61 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}
  have p60 : At a s 227 := c.atPC pc
  have r60 := site60 e p60
  let u62 : Cpu := {u61 with regs := {u61.regs with rsp := u61.regs.rsp+8, r15 := u61.mem.readSize .q u61.regs.rsp}, rip := u61.rip+2}
  have p61 : At a u61 231 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have sp61 : u61.regs.rsp = (buffers a).sp - 48 := by
    change s.regs.rsp + 40 = _
    rw [c.sp]
    unfold frameBase; bv_omega
  have w0 := restore_word e c 0 (by simp [saved]) u61.regs.rsp (by
    rw [sp61]
    unfold saveBase frameBase
    bv_omega)
  have r61 := site61 e p61
  let u63 : Cpu := {u62 with regs := {u62.regs with rsp := u62.regs.rsp+8, r14 := u62.mem.readSize .q u62.regs.rsp}, rip := u62.rip+2}
  have p62 : At a u62 233 := by
    refine ⟨?_,c.live,c.frame⟩
    change u61.rip + 2 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have sp62 : u62.regs.rsp = (buffers a).sp - 40 := by
    change u61.regs.rsp + 8 = _
    rw [sp61]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u62.regs.rsp (by
    rw [sp62]
    unfold saveBase frameBase
    bv_omega)
  have r62 := site62 e p62
  let u64 : Cpu := {u63 with regs := {u63.regs with rsp := u63.regs.rsp+8, r13 := u63.mem.readSize .q u63.regs.rsp}, rip := u63.rip+2}
  have p63 : At a u63 235 := by
    refine ⟨?_,c.live,c.frame⟩
    change u62.rip + 2 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have sp63 : u63.regs.rsp = (buffers a).sp - 32 := by
    change u62.regs.rsp + 8 = _
    rw [sp62]
    bv_omega
  have w2 := restore_word e c 2 (by simp [saved]) u63.regs.rsp (by
    rw [sp63]
    unfold saveBase frameBase
    bv_omega)
  have r63 := site63 e p63
  let u65 : Cpu := {u64 with regs := {u64.regs with rsp := u64.regs.rsp+8, r12 := u64.mem.readSize .q u64.regs.rsp}, rip := u64.rip+2}
  have p64 : At a u64 237 := by
    refine ⟨?_,c.live,c.frame⟩
    change u63.rip + 2 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have sp64 : u64.regs.rsp = (buffers a).sp - 24 := by
    change u63.regs.rsp + 8 = _
    rw [sp63]
    bv_omega
  have w3 := restore_word e c 3 (by simp [saved]) u64.regs.rsp (by
    rw [sp64]
    unfold saveBase frameBase
    bv_omega)
  have r64 := site64 e p64
  let u66 : Cpu := {u65 with regs := {u65.regs with rsp := u65.regs.rsp+8, rbp := u65.mem.readSize .q u65.regs.rsp}, rip := u65.rip+1}
  have p65 : At a u65 239 := by
    refine ⟨?_,c.live,c.frame⟩
    change u64.rip + 2 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have sp65 : u65.regs.rsp = (buffers a).sp - 16 := by
    change u64.regs.rsp + 8 = _
    rw [sp64]
    bv_omega
  have w4 := restore_word e c 4 (by simp [saved]) u65.regs.rsp (by
    rw [sp65]
    unfold saveBase frameBase
    bv_omega)
  have r65 := site65 e p65
  let u67 : Cpu := {u66 with regs := {u66.regs with rsp := u66.regs.rsp+8, rbx := u66.mem.readSize .q u66.regs.rsp}, rip := u66.rip+1}
  have p66 : At a u66 240 := by
    refine ⟨?_,c.live,c.frame⟩
    change u65.rip + 1 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  have sp66 : u66.regs.rsp = (buffers a).sp - 8 := by
    change u65.regs.rsp + 8 = _
    rw [sp65]
    bv_omega
  have w5 := restore_word e c 5 (by simp [saved]) u66.regs.rsp (by
    rw [sp66]
    unfold saveBase frameBase
    bv_omega)
  have r66 := site66 e p66
  let u68 : Cpu := {u67 with regs := {u67.regs with rsp := u67.regs.rsp+8}, rip := u67.mem.readSize .q u67.regs.rsp}
  have p67 : At a u67 241 := by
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
  have r67 := site67 e p67 (by rw [ret]; exact e.canonicalReturn)
  have path := (((((((r60.append r61).append r62).append r63).append r64).append r65).append r66).append r67)
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u68.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w5
    · exact w4
    · exact w3
    · exact w2
    · exact w1
    · exact w0
  have stack : u68.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp67
  refine ⟨u68,?_,restored e c rfl rfl ret result stack rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p60.pc,p61.pc,p62.pc,p63.pc,p64.pc,p65.pc,p66.pc,p67.pc,
    sp61,sp62,sp63,sp64,sp65,sp66,sp67] at path
  exact path


end Quic.PeerStream.X86_64
