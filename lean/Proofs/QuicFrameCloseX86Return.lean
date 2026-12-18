import Proofs.QuicFrameCloseX86Restore

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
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
  [⟨p.entry + 91, 4, []⟩,
   ⟨p.entry + 95, 2, [(.read,p.sp-32,8)]⟩,
   ⟨p.entry + 97, 2, [(.read,p.sp-24,8)]⟩,
   ⟨p.entry + 99, 1, [(.read,p.sp-16,8)]⟩,
   ⟨p.entry + 100, 1, [(.read,p.sp-8,8)]⟩,
   ⟨p.entry + 101, 1, [(.read,p.sp,8)]⟩]

theorem restore_exit {code : Address} (e : Loaded load a) (c : Control a m s) (pc : s.rip = (buffers a).entry + 91)
    (result : s.regs.rax = code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes t.mem = bytes s.mem := by
  have p26 : At a s 91 := c.atPC pc
  let u27 : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}
  have r26 : Runs a _ s u27 := site26 e p26
  let u28 : Cpu := {u27 with regs := {u27.regs with rsp := u27.regs.rsp+8, r13 := u27.mem.readSize .q u27.regs.rsp}, rip := u27.rip+2}
  have p27 : At a u27 95 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  have sp69 : u27.regs.rsp = (buffers a).sp - 32 := by
    change s.regs.rsp + 40 = _
    rw [c.sp]
    unfold frameBase; bv_omega
  have w0 := restore_word e c 0 (by simp [saved]) u27.regs.rsp (by
    rw [sp69]; unfold saveBase frameBase; bv_omega)
  have r27 : Runs a _ u27 u28 := site27 e p27
  let u29 : Cpu := {u28 with regs := {u28.regs with rsp := u28.regs.rsp+8, r12 := u28.mem.readSize .q u28.regs.rsp}, rip := u28.rip+2}
  have p28 : At a u28 97 := by
    refine ⟨?_,c.live,c.frame⟩
    change u27.rip + 2 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have sp70 : u28.regs.rsp = (buffers a).sp - 24 := by
    change u27.regs.rsp + 8 = _
    rw [sp69]
    bv_omega
  have w1 := restore_word e c 1 (by simp [saved]) u28.regs.rsp (by
    rw [sp70]; unfold saveBase frameBase; bv_omega)
  have r28 : Runs a _ u28 u29 := site28 e p28
  let u30 : Cpu := {u29 with regs := {u29.regs with rsp := u29.regs.rsp+8, rbp := u29.mem.readSize .q u29.regs.rsp}, rip := u29.rip+1}
  have p29 : At a u29 99 := by
    refine ⟨?_,c.live,c.frame⟩
    change u28.rip + 2 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have sp71 : u29.regs.rsp = (buffers a).sp - 16 := by
    change u28.regs.rsp + 8 = _
    rw [sp70]
    bv_omega
  have w2 := restore_word e c 2 (by simp [saved]) u29.regs.rsp (by
    rw [sp71]; unfold saveBase frameBase; bv_omega)
  have r29 : Runs a _ u29 u30 := site29 e p29
  let u31 : Cpu := {u30 with regs := {u30.regs with rsp := u30.regs.rsp+8, rbx := u30.mem.readSize .q u30.regs.rsp}, rip := u30.rip+1}
  have p30 : At a u30 100 := by
    refine ⟨?_,c.live,c.frame⟩
    change u29.rip + 1 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have sp72 : u30.regs.rsp = (buffers a).sp - 8 := by
    change u29.regs.rsp + 8 = _
    rw [sp71]
    bv_omega
  have w3 := restore_word e c 3 (by simp [saved]) u30.regs.rsp (by
    rw [sp72]; unfold saveBase frameBase; bv_omega)
  have r30 : Runs a _ u30 u31 := site30 e p30
  let u32 : Cpu := {u31 with regs := {u31.regs with rsp := u31.regs.rsp+8}, rip := u31.mem.readSize .q u31.regs.rsp}
  have p31 : At a u31 101 := by
    refine ⟨?_,c.live,c.frame⟩
    change u30.rip + 1 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have sp73 : u31.regs.rsp = (buffers a).sp := by
    change u30.regs.rsp + 8 = _
    rw [sp72]
    bv_omega
  have ret : u31.mem.readSize .q u31.regs.rsp = (buffers a).ret := by
    rw [sp73]; exact caller_return e c.frame
  have r31 : Runs a _ u31 u32 := site31 e p31 (by rw [ret];exact e.canonicalReturn)
  have path := ((((r26.append r27).append r28).append r29).append r30).append r31
  have registers : ∀ j, Quic.HeapFree.X86_64.preserved j →
      u32.regs.get j = a.initial.regs.get j := by
    intro j keep
    rcases keep with rfl|rfl|rfl|rfl|rfl|rfl
    · exact w3
    · exact w2
    · exact w1
    · exact w0
    · exact c.reserved.1
    · exact c.reserved.2
  have stack : u32.regs.rsp = (buffers a).sp + 8 := congrArg (· + 8) sp73
  refine ⟨u32,?_,restored e c rfl rfl ret result stack rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  rw [p26.pc,p27.pc,p28.pc,p29.pc,p30.pc,p31.pc,sp69,sp70,sp71,sp72,sp73] at path
  exact path

end Quic.FrameClose.X86_64
