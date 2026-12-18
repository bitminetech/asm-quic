import Proofs.QuicRecordSentARM64Restore

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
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
  [⟨p.entry + 236, 4, [(.read, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 240, 4, [(.read, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 244, 4, [(.read, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 248, 4, [(.read, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 252, 4, []⟩]

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.pc = (buffers a).entry + 236) (result : reg s 0 = 0) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done a m t ∧ bytes t.mem = bytes s.mem := by
  have p59 : At a s 236 := c.atPC pc
  let u60 := opa94363f7 s
  have w6 := restore_word e c 6 (by simp [saved]) (s.sp+48) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w7 := restore_word e c 7 (by simp [saved]) (s.sp+48+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r59 := site59 e p59 (aligned_sp e c.sp) w6.1 w7.1
  let u61 := opa9425bf5 u60
  have p60 : At a u60 240 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  have w4 := restore_word e c 4 (by simp [saved]) (s.sp+32) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w5 := restore_word e c 5 (by simp [saved]) (s.sp+32+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r60 := site60 e p60 (aligned_sp e c.sp) w4.1 w5.1
  let u62 := opa94153f3 u61
  have p61 : At a u61 244 := by
    refine ⟨?_,c.live,c.frame⟩
    change u60.pc + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have w2 := restore_word e c 2 (by simp [saved]) (s.sp+16) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w3 := restore_word e c 3 (by simp [saved]) (s.sp+16+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r61 := site61 e p61 (aligned_sp e c.sp) w2.1 w3.1
  let u63 := opa8c67bfd u62
  have p62 : At a u62 248 := by
    refine ⟨?_,c.live,c.frame⟩
    change u61.pc + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have w0 := restore_word e c 0 (by simp [saved]) (s.sp) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w1 := restore_word e c 1 (by simp [saved]) (s.sp+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r62 := site62 e p62 (aligned_sp e c.sp) w0.1 w1.1
  let u64 := opd65f03c0 u63
  have p63 : At a u63 252 := by
    refine ⟨?_,c.live,c.frame⟩
    change u62.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have r63 := site63 e p63
  have path := ((((r59.append r60).append r61).append r62).append r63)
  have restoredPC : u64.pc = (buffers a).ret := w1.2.trans e.returning
  have stack : u64.sp = (buffers a).sp := by
    change s.sp + 96 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat → u64.regs.read j = a.initial.regs.read j := by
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
  refine ⟨u64,?_,restored e c rfl rfl restoredPC result stack rfl rfl rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  have norm : frameBase (buffers a) + 0 = frameBase (buffers a) := by simp
  have log : exitLog (buffers a) =
      [observe (buffers a).entry 59 s,
       observe (buffers a).entry 60 u60,
       observe (buffers a).entry 61 u61,
       observe (buffers a).entry 62 u62,
       observe (buffers a).entry 63 u63] := by
    simp only [exitLog,List.drop_succ_cons,List.drop_zero,observe, norm]
    rw [show s.sp = frameBase (buffers a) from c.sp,
      show u60.sp = frameBase (buffers a) from c.sp,
      show u61.sp = frameBase (buffers a) from c.sp,
      show u62.sp = frameBase (buffers a) from c.sp]
    rfl
  rw [log]
  exact path

end Quic.RecordSent.ARM64
