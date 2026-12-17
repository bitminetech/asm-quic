import Proofs.QuicConnFreeARM64Restore
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.pc = (buffers a).entry + 292) (zero : reg s 0 = 0) :
    ∃ t, Runs a ((epilogue (buffers a) a.input.layout).drop 5) s t ∧ Done a m t := by
  let u74 := opa94573fb s
  have p73 : At a s 292 := c.atPC pc
  have w10 := restore_word e c 10 (by simp [saved]) (s.sp+80) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w11 := restore_word e c 11 (by simp [saved]) (s.sp+80+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r73 := site73 e p73 (aligned_sp e c.sp) w10.1 w11.1
  let u75 := opa9446bf9 u74
  have p74 : At a u74 296 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p73.pc,BitVec.add_assoc]
    rfl
  have w8 := restore_word e c 8 (by simp [saved]) (s.sp+64) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w9 := restore_word e c 9 (by simp [saved]) (s.sp+64+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r74 := site74 e p74 (aligned_sp e c.sp) w8.1 w9.1
  let u76 := opa94363f7 u75
  have p75 : At a u75 300 := by
    refine ⟨?_,c.live,c.frame⟩
    change u74.pc + 4 = _
    rw [p74.pc,BitVec.add_assoc]
    rfl
  have w6 := restore_word e c 6 (by simp [saved]) (s.sp+48) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w7 := restore_word e c 7 (by simp [saved]) (s.sp+48+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r75 := site75 e p75 (aligned_sp e c.sp) w6.1 w7.1
  let u77 := opa9425bf5 u76
  have p76 : At a u76 304 := by
    refine ⟨?_,c.live,c.frame⟩
    change u75.pc + 4 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  have w4 := restore_word e c 4 (by simp [saved]) (s.sp+32) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w5 := restore_word e c 5 (by simp [saved]) (s.sp+32+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r76 := site76 e p76 (aligned_sp e c.sp) w4.1 w5.1
  let u78 := opa94153f3 u77
  have p77 : At a u77 308 := by
    refine ⟨?_,c.live,c.frame⟩
    change u76.pc + 4 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have w2 := restore_word e c 2 (by simp [saved]) (s.sp+16) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w3 := restore_word e c 3 (by simp [saved]) (s.sp+16+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r77 := site77 e p77 (aligned_sp e c.sp) w2.1 w3.1
  let u79 := opa8c87bfd u78
  have p78 : At a u78 312 := by
    refine ⟨?_,c.live,c.frame⟩
    change u77.pc + 4 = _
    rw [p77.pc,BitVec.add_assoc]
    rfl
  have w0 := restore_word e c 0 (by simp [saved]) (s.sp) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w1 := restore_word e c 1 (by simp [saved]) (s.sp+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r78 := site78 e p78 (aligned_sp e c.sp) w0.1 w1.1
  let u80 := opd65f03c0 u79
  have p79 : At a u79 316 := by
    refine ⟨?_,c.live,c.frame⟩
    change u78.pc + 4 = _
    rw [p78.pc,BitVec.add_assoc]
    rfl
  have r79 := site79 e p79
  have path := ((((((r73.append r74).append r75).append r76).append r77).append r78).append r79)
  have restoredPC : u80.pc = (buffers a).ret := w1.2
  have stack : u80.sp = (buffers a).sp := by
    change s.sp + 128 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat → u80.regs.read j = a.initial.regs.read j := by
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
  refine ⟨u80,?_,restored e c rfl rfl restoredPC zero stack rfl rfl rfl registers⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  have norm : frameBase (buffers a) + 0 = frameBase (buffers a) := by simp
  have log : (epilogue (buffers a) a.input.layout).drop 5 =
      [observe (buffers a).entry 73 s,
       observe (buffers a).entry 74 u74,
       observe (buffers a).entry 75 u75,
       observe (buffers a).entry 76 u76,
       observe (buffers a).entry 77 u77,
       observe (buffers a).entry 78 u78,
       observe (buffers a).entry 79 u79] := by
    simp only [epilogue,List.drop_succ_cons,List.drop_zero,observe, norm]
    rw [show s.sp = frameBase (buffers a) from c.sp,
      show u74.sp = frameBase (buffers a) from c.sp,
      show u75.sp = frameBase (buffers a) from c.sp,
      show u76.sp = frameBase (buffers a) from c.sp,
      show u77.sp = frameBase (buffers a) from c.sp,
      show u78.sp = frameBase (buffers a) from c.sp]
    rfl
  rw [log]
  exact path

end Quic.ConnFree.ARM64
