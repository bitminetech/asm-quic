import Proofs.QuicOnStreamWriteARM64Restore

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

set_option linter.unusedSimpArgs false
set_option maxRecDepth 50000

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 268, 4, [(.read, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 272, 4, [(.read, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 276, 4, [(.read, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 280, 4, [(.read, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 284, 4, []⟩]

theorem restore_exit (e : Loaded load a) (c : Restorable a m s) (pc : s.pc = (buffers a).entry + 268) (result : reg s 0 = OnStreamWrite.status) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done a m t ∧ bytes t.mem = bytes s.mem := by
  have p67 : At a s 268 := c.atPC pc
  let u68 := opa94363f7 s
  have w6 := restore_word e c 6 (by simp [saved]) (s.sp+48) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w7 := restore_word e c 7 (by simp [saved]) (s.sp+48+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r67 := site67 e p67 (aligned_sp e c.sp) w6.1 w7.1
  let u69 := opa9425bf5 u68
  have p68 : At a u68 272 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  have w4 := restore_word e c 4 (by simp [saved]) (s.sp+32) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w5 := restore_word e c 5 (by simp [saved]) (s.sp+32+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r68 := site68 e p68 (aligned_sp e c.sp) w4.1 w5.1
  let u70 := opa94153f3 u69
  have p69 : At a u69 276 := by
    refine ⟨?_,c.live,c.frame⟩
    change u68.pc + 4 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  have w2 := restore_word e c 2 (by simp [saved]) (s.sp+16) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w3 := restore_word e c 3 (by simp [saved]) (s.sp+16+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r69 := site69 e p69 (aligned_sp e c.sp) w2.1 w3.1
  let u71 := opa8c67bfd u70
  have p70 : At a u70 280 := by
    refine ⟨?_,c.live,c.frame⟩
    change u69.pc + 4 = _
    rw [p69.pc,BitVec.add_assoc]
    rfl
  have w0 := restore_word e c 0 (by simp [saved]) (s.sp) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w1 := restore_word e c 1 (by simp [saved]) (s.sp+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r70 := site70 e p70 (aligned_sp e c.sp) w0.1 w1.1
  let u72 := opd65f03c0 u71
  have p71 : At a u71 284 := by
    refine ⟨?_,c.live,c.frame⟩
    change u70.pc + 4 = _
    rw [p70.pc,BitVec.add_assoc]
    rfl
  have r71 := site71 e p71
  have path := ((((r67.append r68).append r69).append r70).append r71)
  have restoredPC : u72.pc = (buffers a).ret := w1.2.trans e.returning
  have stack : u72.sp = (buffers a).sp := by
    change s.sp + 96 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat → u72.regs.read j = a.initial.regs.read j := by
    intro j bound
    have cases : j = 18#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 29#5 ∨ j = 30#5 ∨ j = 31#5 := by
      bv_omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c.reserved.1
    · exact w2.2
    · exact w3.2
    · exact w4.2
    · exact w5.2
    · exact w6.2
    · exact w7.2
    · exact c.reserved.2.1
    · exact c.reserved.2.2.1
    · exact c.reserved.2.2.2.1
    · exact c.reserved.2.2.2.2.1
    · exact w0.2
    · exact w1.2
    · exact c.reserved.2.2.2.2.2
  refine ⟨u72,?_,restored e c rfl rfl restoredPC result stack rfl rfl rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  have norm : frameBase (buffers a) + 0 = frameBase (buffers a) := by simp
  have log : exitLog (buffers a) =
      [observe (buffers a).entry 67 s,
       observe (buffers a).entry 68 u68,
       observe (buffers a).entry 69 u69,
       observe (buffers a).entry 70 u70,
       observe (buffers a).entry 71 u71] := by
    simp only [exitLog,List.drop_succ_cons,List.drop_zero,observe, norm]
    rw [show s.sp = frameBase (buffers a) from c.sp,
      show u68.sp = frameBase (buffers a) from c.sp,
      show u69.sp = frameBase (buffers a) from c.sp,
      show u70.sp = frameBase (buffers a) from c.sp]
    rfl
  rw [log]
  exact path

end Quic.OnStreamWrite.ARM64
