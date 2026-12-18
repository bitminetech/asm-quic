import Proofs.QuicCertExtsARM64Restore

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 756, 4, [(.read, saveBase p + 80, 16)]⟩,
   ⟨p.entry + 760, 4, [(.read, saveBase p + 64, 16)]⟩,
   ⟨p.entry + 764, 4, [(.read, saveBase p + 48, 16)]⟩,
   ⟨p.entry + 768, 4, [(.read, saveBase p + 32, 16)]⟩,
   ⟨p.entry + 772, 4, [(.read, saveBase p + 16, 16)]⟩,
   ⟨p.entry + 776, 4, [(.read, saveBase p + 0, 16)]⟩,
   ⟨p.entry + 780, 4, []⟩]

theorem restore_exit {code : Address} (e : Loaded load a) (c : Epilogue a m s) (pc : s.pc = (buffers a).entry + 756) (result : reg s 0 = code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes t.mem = bytes s.mem := by
  let u61 := opa94573fb s
  have p60 : At a s 756 := c.atPC pc
  have w10 := restore_word e c 10 (by simp [saved]) (s.sp+80) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w11 := restore_word e c 11 (by simp [saved]) (s.sp+80+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r60 := site189 e p60 (save_aligned e c.sp) w10.1 w11.1
  let u62 := opa9446bf9 u61
  have p61 : At a u61 760 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have w8 := restore_word e c 8 (by simp [saved]) (s.sp+64) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w9 := restore_word e c 9 (by simp [saved]) (s.sp+64+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r61 := site190 e p61 (save_aligned e c.sp) w8.1 w9.1
  let u63 := opa94363f7 u62
  have p62 : At a u62 764 := by
    refine ⟨?_,c.live,c.frame⟩
    change u61.pc + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have w6 := restore_word e c 6 (by simp [saved]) (s.sp+48) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w7 := restore_word e c 7 (by simp [saved]) (s.sp+48+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r62 := site191 e p62 (save_aligned e c.sp) w6.1 w7.1
  let u64 := opa9425bf5 u63
  have p63 : At a u63 768 := by
    refine ⟨?_,c.live,c.frame⟩
    change u62.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have w4 := restore_word e c 4 (by simp [saved]) (s.sp+32) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w5 := restore_word e c 5 (by simp [saved]) (s.sp+32+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r63 := site192 e p63 (save_aligned e c.sp) w4.1 w5.1
  let u65 := opa94153f3 u64
  have p64 : At a u64 772 := by
    refine ⟨?_,c.live,c.frame⟩
    change u63.pc + 4 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have w2 := restore_word e c 2 (by simp [saved]) (s.sp+16) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w3 := restore_word e c 3 (by simp [saved]) (s.sp+16+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r64 := site193 e p64 (save_aligned e c.sp) w2.1 w3.1
  let u66 := opa8c67bfd u65
  have p65 : At a u65 776 := by
    refine ⟨?_,c.live,c.frame⟩
    change u64.pc + 4 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have w0 := restore_word e c 0 (by simp [saved]) (s.sp) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w1 := restore_word e c 1 (by simp [saved]) (s.sp+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r65 := site194 e p65 (save_aligned e c.sp) w0.1 w1.1
  let u67 := opd65f03c0 u66
  have p66 : At a u66 780 := by
    refine ⟨?_,c.live,c.frame⟩
    change u65.pc + 4 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  have r66 := site195 e p66
  have path := ((((((r60.append r61).append r62).append r63).append r64).append r65).append r66)
  have restoredPC : u67.pc = (buffers a).ret := w1.2.trans e.returning
  have stack : u67.sp = (buffers a).sp := by
    change s.sp + 96 = _
    rw [c.sp]
    unfold saveBase frameBase
    bv_omega
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat → u67.readReg64 (.gpr j) = a.initial.readReg64 (.gpr j) := by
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
    · exact w8.2
    · exact w9.2
    · exact w10.2
    · exact w11.2
    · exact w0.2
    · exact w1.2
    · exact c.reserved.2
  refine ⟨u67,?_,restored e c rfl rfl restoredPC result stack rfl rfl rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  have norm : saveBase (buffers a) + 0 = saveBase (buffers a) := by simp
  have log : exitLog (buffers a) =
      [observe (buffers a).entry 189 s,
       observe (buffers a).entry 190 u61,
       observe (buffers a).entry 191 u62,
       observe (buffers a).entry 192 u63,
       observe (buffers a).entry 193 u64,
       observe (buffers a).entry 194 u65,
       observe (buffers a).entry 195 u66] := by
    simp only [exitLog,List.drop_succ_cons,List.drop_zero,observe, norm]
    rw [show s.sp = saveBase (buffers a) from c.sp,
      show u61.sp = saveBase (buffers a) from c.sp,
      show u62.sp = saveBase (buffers a) from c.sp,
      show u63.sp = saveBase (buffers a) from c.sp,
      show u64.sp = saveBase (buffers a) from c.sp,
      show u65.sp = saveBase (buffers a) from c.sp]
    rfl
  rw [log]
  exact path


end Quic.CertExts.ARM64
