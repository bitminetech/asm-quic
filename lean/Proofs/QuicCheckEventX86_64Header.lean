import Proofs.QuicCheckEventX86_64Loads

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false
open Quic.Vget.X86_64 (carry allOnes)
theorem cmp7 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 7) {x : Address} (lhs : s.regs.rcx = x) :
    Route c s [ev c.d.a 7,ev c.d.a 11]
      (tested s x 16 (atByte c.d.a.entry (if 16 ≤ x.toNat then 17 else 234))) := by
  let u := tested s x 16 (atByte c.d.a.entry 11)
  have one : Route c s [ev c.d.a 7] u := by
    refine quiet (i := 2) (op := ⟨.bin .cmp .q (.reg .rcx) (.imm 16),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 11 := rfl
  apply one.append (ys := [ev c.d.a 11])
  refine quiet (i := 3) (op := ⟨.jcc .b 217,6⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b u.flags = decide (¬ (16 ≤ x.toNat)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : 16 ≤ x.toNat
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 6#64 + 217 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp20 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 20) {x : Address} (lhs : s.regs.r8 = x) :
    Route c s [ev c.d.a 20,ev c.d.a 24]
      (tested s x 16 (atByte c.d.a.entry (if 16 ≤ x.toNat then 30 else 234))) := by
  let u := tested s x 16 (atByte c.d.a.entry 24)
  have one : Route c s [ev c.d.a 20] u := by
    refine quiet (i := 5) (op := ⟨.bin .cmp .q (.reg .r8) (.imm 16),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 24 := rfl
  apply one.append (ys := [ev c.d.a 24])
  refine quiet (i := 6) (op := ⟨.jcc .b 204,6⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b u.flags = decide (¬ (16 ≤ x.toNat)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : 16 ≤ x.toNat
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 6#64 + 204 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

end Quic.CheckEvent.X86_64
