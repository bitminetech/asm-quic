import Proofs.QuicStreamFreeARM64Restore
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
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

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.pc = (buffers a).entry + 268) (zero : reg s 0 = 0) :
    ∃ t, Runs a ((epilogue (buffers a) a.input.layout).drop 2) s t ∧ Done a m t := by
  let u68 := opa94573fb s
  have p67 : At a s 268 := c.atPC pc
  have w10 := restore_word e c 10 (by simp [saved]) (s.sp+80) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w11 := restore_word e c 11 (by simp [saved]) (s.sp+80+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r67 := site67 e p67 (aligned_sp e c.sp) w10.1 w11.1
  let u69 := opa9446bf9 u68
  have p68 : At a u68 272 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  have w8 := restore_word e c 8 (by simp [saved]) (s.sp+64) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w9 := restore_word e c 9 (by simp [saved]) (s.sp+64+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r68 := site68 e p68 (aligned_sp e c.sp) w8.1 w9.1
  let u70 := opa94363f7 u69
  have p69 : At a u69 276 := by
    refine ⟨?_,c.live,c.frame⟩
    change u68.pc + 4 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  have w6 := restore_word e c 6 (by simp [saved]) (s.sp+48) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w7 := restore_word e c 7 (by simp [saved]) (s.sp+48+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r69 := site69 e p69 (aligned_sp e c.sp) w6.1 w7.1
  let u71 := opa9425bf5 u70
  have p70 : At a u70 280 := by
    refine ⟨?_,c.live,c.frame⟩
    change u69.pc + 4 = _
    rw [p69.pc,BitVec.add_assoc]
    rfl
  have w4 := restore_word e c 4 (by simp [saved]) (s.sp+32) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w5 := restore_word e c 5 (by simp [saved]) (s.sp+32+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r70 := site70 e p70 (aligned_sp e c.sp) w4.1 w5.1
  let u72 := opa94153f3 u71
  have p71 : At a u71 284 := by
    refine ⟨?_,c.live,c.frame⟩
    change u70.pc + 4 = _
    rw [p70.pc,BitVec.add_assoc]
    rfl
  have w2 := restore_word e c 2 (by simp [saved]) (s.sp+16) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w3 := restore_word e c 3 (by simp [saved]) (s.sp+16+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r71 := site71 e p71 (aligned_sp e c.sp) w2.1 w3.1
  let u73 := opa8c87bfd u72
  have p72 : At a u72 288 := by
    refine ⟨?_,c.live,c.frame⟩
    change u71.pc + 4 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  have w0 := restore_word e c 0 (by simp [saved]) (s.sp) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w1 := restore_word e c 1 (by simp [saved]) (s.sp+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r72 := site72 e p72 (aligned_sp e c.sp) w0.1 w1.1
  let u74 := opd65f03c0 u73
  have p73 : At a u73 292 := by
    refine ⟨?_,c.live,c.frame⟩
    change u72.pc + 4 = _
    rw [p72.pc,BitVec.add_assoc]
    rfl
  have r73 := site73 e p73
  have path := ((((((r67.append r68).append r69).append r70).append r71).append r72).append r73)
  have restoredPC : u74.pc = (buffers a).ret := w1.2
  have stack : u74.sp = (buffers a).sp := by
    change s.sp + 128 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat → u74.regs.read j = a.initial.regs.read j := by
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
  refine ⟨u74,?_,restored e c rfl rfl restoredPC zero stack rfl rfl rfl registers⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  have norm : frameBase (buffers a) + 0 = frameBase (buffers a) := by simp
  have log : (epilogue (buffers a) a.input.layout).drop 2 =
      [observe (buffers a).entry 67 s,
       observe (buffers a).entry 68 u68,
       observe (buffers a).entry 69 u69,
       observe (buffers a).entry 70 u70,
       observe (buffers a).entry 71 u71,
       observe (buffers a).entry 72 u72,
       observe (buffers a).entry 73 u73] := by
    simp only [epilogue,List.drop_succ_cons,List.drop_zero,observe, norm]
    rw [show s.sp = frameBase (buffers a) from c.sp,
      show u68.sp = frameBase (buffers a) from c.sp,
      show u69.sp = frameBase (buffers a) from c.sp,
      show u70.sp = frameBase (buffers a) from c.sp,
      show u71.sp = frameBase (buffers a) from c.sp,
      show u72.sp = frameBase (buffers a) from c.sp]
    rfl
  rw [log]
  exact path

theorem clear_exit (e : Loaded load a) (c : Control a m s) (pc : s.pc = position (buffers a) .unlinked) :
    ∃ t, Runs a (epilogue (buffers a) a.input.layout) s t ∧
      Done a ((clear a.input.layout).apply m) t := by
  obtain ⟨u,run,ctl,next,status⟩ := clear_used e c pc
  obtain ⟨t,finish,done⟩ := restore_exit e ctl next status
  have full := run.append finish
  rw [List.take_append_drop] at full
  exact ⟨t,full,done⟩

end Quic.StreamFree.ARM64
