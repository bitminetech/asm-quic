import Proofs.QuicCheckEventX86_64Front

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
theorem cmp43 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 43) {x y : Address} (lhs : s.regs.rcx = x) (rhs : s.regs.r8 = y) :
    Route c s [ev c.d.a 43,ev c.d.a 46]
      (tested s x y (atByte c.d.a.entry (if y.toNat ≤ x.toNat then 52 else 234))) := by
  let u := tested s x y (atByte c.d.a.entry 46)
  have one : Route c s [ev c.d.a 43] u := by
    refine quiet (i := 9) (op := ⟨.bin .cmp .q (.reg .rcx) (.reg .r8),3⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,rhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 46 := rfl
  apply one.append (ys := [ev c.d.a 46])
  refine quiet (i := 10) (op := ⟨.jcc .b 182,6⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b u.flags = decide (¬ (y.toNat ≤ x.toNat)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : y.toNat ≤ x.toNat
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 6#64 + 182 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp113 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 113) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 113,ev c.d.a 119]
      (tested s x 65536 (atByte c.d.a.entry (if x.toNat < 65536 then 121 else 234))) := by
  let u := tested s x 65536 (atByte c.d.a.entry 119)
  have one : Route c s [ev c.d.a 113] u := by
    refine quiet (i := 30) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 65536),6⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 119 := rfl
  apply one.append (ys := [ev c.d.a 119])
  refine quiet (i := 31) (op := ⟨.jcc .ae 113,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .ae u.flags = decide (¬ (x.toNat < 65536)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat < 65536
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 113 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp196 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 196) {x y : Address} (lhs : s.regs.r8 = x) (rhs : s.regs.rax = y) :
    Route c s [ev c.d.a 196,ev c.d.a 199]
      (tested s x y (atByte c.d.a.entry (if y.toNat ≤ x.toNat then 201 else 234))) := by
  let u := tested s x y (atByte c.d.a.entry 199)
  have one : Route c s [ev c.d.a 196] u := by
    refine quiet (i := 55) (op := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,rhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 199 := rfl
  apply one.append (ys := [ev c.d.a 199])
  refine quiet (i := 56) (op := ⟨.jcc .b 33,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b u.flags = decide (¬ (y.toNat ≤ x.toNat)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : y.toNat ≤ x.toNat
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 33 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp125 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 125) {x y : Address} (lhs : s.regs.r8 = x) (rhs : s.regs.rax = y) :
    Route c s [ev c.d.a 125,ev c.d.a 128]
      (tested s x y (atByte c.d.a.entry (if y.toNat ≤ x.toNat then 130 else 234))) := by
  let u := tested s x y (atByte c.d.a.entry 128)
  have one : Route c s [ev c.d.a 125] u := by
    refine quiet (i := 33) (op := ⟨.bin .cmp .q (.reg .r8) (.reg .rax),3⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,rhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 128 := rfl
  apply one.append (ys := [ev c.d.a 128])
  refine quiet (i := 34) (op := ⟨.jcc .b 104,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b u.flags = decide (¬ (y.toNat ≤ x.toNat)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : y.toNat ≤ x.toNat
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 104 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

end Quic.CheckEvent.X86_64
