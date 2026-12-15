import Proofs.QuicCheckEventX86_64Compare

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
theorem cmp56 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 56) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 56,ev c.d.a 60]
      (tested s x 1 (atByte c.d.a.entry (if x.toNat = 1 then 103 else 62))) := by
  let u := tested s x 1 (atByte c.d.a.entry 60)
  have one : Route c s [ev c.d.a 56] u := by
    refine quiet (i := 12) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 1),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 60 := rfl
  apply one.append (ys := [ev c.d.a 60])
  refine quiet (i := 13) (op := ⟨.jcc .e 41,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .e u.flags = decide (x.toNat = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 1
  · have delta : u.rip + 2#64 + 41 = atByte c.d.a.entry 103 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]

theorem cmp62 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 62) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 62,ev c.d.a 66]
      (tested s x 2 (atByte c.d.a.entry (if x.toNat = 2 then 144 else 68))) := by
  let u := tested s x 2 (atByte c.d.a.entry 66)
  have one : Route c s [ev c.d.a 62] u := by
    refine quiet (i := 14) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 2),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 66 := rfl
  apply one.append (ys := [ev c.d.a 66])
  refine quiet (i := 15) (op := ⟨.jcc .e 76,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .e u.flags = decide (x.toNat = 2) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 2
  · have delta : u.rip + 2#64 + 76 = atByte c.d.a.entry 144 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]

theorem cmp68 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 68) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 68,ev c.d.a 72]
      (tested s x 3 (atByte c.d.a.entry (if x.toNat = 3 then 174 else 74))) := by
  let u := tested s x 3 (atByte c.d.a.entry 72)
  have one : Route c s [ev c.d.a 68] u := by
    refine quiet (i := 16) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 3),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 72 := rfl
  apply one.append (ys := [ev c.d.a 72])
  refine quiet (i := 17) (op := ⟨.jcc .e 100,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .e u.flags = decide (x.toNat = 3) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 3
  · have delta : u.rip + 2#64 + 100 = atByte c.d.a.entry 174 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]

theorem cmp74 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 74) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 74,ev c.d.a 78]
      (tested s x 4 (atByte c.d.a.entry (if x.toNat = 4 then 182 else 80))) := by
  let u := tested s x 4 (atByte c.d.a.entry 78)
  have one : Route c s [ev c.d.a 74] u := by
    refine quiet (i := 18) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 4),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 78 := rfl
  apply one.append (ys := [ev c.d.a 78])
  refine quiet (i := 19) (op := ⟨.jcc .e 102,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .e u.flags = decide (x.toNat = 4) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 4
  · have delta : u.rip + 2#64 + 102 = atByte c.d.a.entry 182 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]

theorem cmp80 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 80) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 80,ev c.d.a 84]
      (tested s x 5 (atByte c.d.a.entry (if x.toNat = 5 then 203 else 86))) := by
  let u := tested s x 5 (atByte c.d.a.entry 84)
  have one : Route c s [ev c.d.a 80] u := by
    refine quiet (i := 20) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 5),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 84 := rfl
  apply one.append (ys := [ev c.d.a 84])
  refine quiet (i := 21) (op := ⟨.jcc .e 117,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .e u.flags = decide (x.toNat = 5) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 5
  · have delta : u.rip + 2#64 + 117 = atByte c.d.a.entry 203 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]

theorem cmp86 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 86) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 86,ev c.d.a 90]
      (tested s x 6 (atByte c.d.a.entry (if x.toNat = 6 then 211 else 92))) := by
  let u := tested s x 6 (atByte c.d.a.entry 90)
  have one : Route c s [ev c.d.a 86] u := by
    refine quiet (i := 22) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 6),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 90 := rfl
  apply one.append (ys := [ev c.d.a 90])
  refine quiet (i := 23) (op := ⟨.jcc .e 119,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .e u.flags = decide (x.toNat = 6) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 6
  · have delta : u.rip + 2#64 + 119 = atByte c.d.a.entry 211 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]

theorem cmp92 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 92) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 92,ev c.d.a 96]
      (tested s x 7 (atByte c.d.a.entry (if x.toNat = 7 then 211 else 98))) := by
  let u := tested s x 7 (atByte c.d.a.entry 96)
  have one : Route c s [ev c.d.a 92] u := by
    refine quiet (i := 24) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 7),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 96 := rfl
  apply one.append (ys := [ev c.d.a 96])
  refine quiet (i := 25) (op := ⟨.jcc .e 113,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .e u.flags = decide (x.toNat = 7) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 7
  · have delta : u.rip + 2#64 + 113 = atByte c.d.a.entry 211 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]

theorem cmp103 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 103) {x : Address} (lhs : s.regs.r8 = x) :
    Route c s [ev c.d.a 103,ev c.d.a 107]
      (tested s x 64 (atByte c.d.a.entry (if 64 ≤ x.toNat then 109 else 234))) := by
  let u := tested s x 64 (atByte c.d.a.entry 107)
  have one : Route c s [ev c.d.a 103] u := by
    refine quiet (i := 27) (op := ⟨.bin .cmp .q (.reg .r8) (.imm 64),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 107 := rfl
  apply one.append (ys := [ev c.d.a 107])
  refine quiet (i := 28) (op := ⟨.jcc .b 125,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b u.flags = decide (¬ (64 ≤ x.toNat)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : 64 ≤ x.toNat
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 125 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp144 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 144) {x : Address} (lhs : s.regs.r8 = x) :
    Route c s [ev c.d.a 144,ev c.d.a 148]
      (tested s x 120 (atByte c.d.a.entry (if x.toNat = 120 then 150 else 234))) := by
  let u := tested s x 120 (atByte c.d.a.entry 148)
  have one : Route c s [ev c.d.a 144] u := by
    refine quiet (i := 39) (op := ⟨.bin .cmp .q (.reg .r8) (.imm 120),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 148 := rfl
  apply one.append (ys := [ev c.d.a 148])
  refine quiet (i := 40) (op := ⟨.jcc .ne 84,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .ne u.flags = decide (¬ (x.toNat = 120)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 120
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 84 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp154 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 154) {x : Address} (lhs : s.regs.rax = x) :
    Route c s [ev c.d.a 154,ev c.d.a 158]
      (tested s x 48 (atByte c.d.a.entry (if x.toNat ≤ 48 then 160 else 234))) := by
  let u := tested s x 48 (atByte c.d.a.entry 158)
  have one : Route c s [ev c.d.a 154] u := by
    refine quiet (i := 42) (op := ⟨.bin .cmp .q (.reg .rax) (.imm 48),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 158 := rfl
  apply one.append (ys := [ev c.d.a 158])
  refine quiet (i := 43) (op := ⟨.jcc .a 74,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .a u.flags = decide (¬ (x.toNat ≤ 48)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat ≤ 48
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 74 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp174 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 174) {x : Address} (lhs : s.regs.r8 = x) :
    Route c s [ev c.d.a 174,ev c.d.a 178]
      (tested s x 32 (atByte c.d.a.entry (if x.toNat = 32 then 180 else 234))) := by
  let u := tested s x 32 (atByte c.d.a.entry 178)
  have one : Route c s [ev c.d.a 174] u := by
    refine quiet (i := 48) (op := ⟨.bin .cmp .q (.reg .r8) (.imm 32),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 178 := rfl
  apply one.append (ys := [ev c.d.a 178])
  refine quiet (i := 49) (op := ⟨.jcc .ne 54,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .ne u.flags = decide (¬ (x.toNat = 32)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 32
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 54 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp182 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 182) {x : Address} (lhs : s.regs.r8 = x) :
    Route c s [ev c.d.a 182,ev c.d.a 186]
      (tested s x 32 (atByte c.d.a.entry (if 32 ≤ x.toNat then 188 else 234))) := by
  let u := tested s x 32 (atByte c.d.a.entry 186)
  have one : Route c s [ev c.d.a 182] u := by
    refine quiet (i := 51) (op := ⟨.bin .cmp .q (.reg .r8) (.imm 32),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 186 := rfl
  apply one.append (ys := [ev c.d.a 186])
  refine quiet (i := 52) (op := ⟨.jcc .b 46,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b u.flags = decide (¬ (32 ≤ x.toNat)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : 32 ≤ x.toNat
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 46 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp203 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 203) {x : Address} (lhs : s.regs.r8 = x) :
    Route c s [ev c.d.a 203,ev c.d.a 207]
      (tested s x 24 (atByte c.d.a.entry (if x.toNat = 24 then 209 else 234))) := by
  let u := tested s x 24 (atByte c.d.a.entry 207)
  have one : Route c s [ev c.d.a 203] u := by
    refine quiet (i := 58) (op := ⟨.bin .cmp .q (.reg .r8) (.imm 24),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 207 := rfl
  apply one.append (ys := [ev c.d.a 207])
  refine quiet (i := 59) (op := ⟨.jcc .ne 25,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .ne u.flags = decide (¬ (x.toNat = 24)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 24
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 25 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

theorem cmp211 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 211) {x : Address} (lhs : s.regs.r8 = x) :
    Route c s [ev c.d.a 211,ev c.d.a 215]
      (tested s x 32 (atByte c.d.a.entry (if x.toNat = 32 then 217 else 234))) := by
  let u := tested s x 32 (atByte c.d.a.entry 215)
  have one : Route c s [ev c.d.a 211] u := by
    refine quiet (i := 61) (op := ⟨.bin .cmp .q (.reg .r8) (.imm 32),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [u,tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,lhs,
      pc,atByte,BitVec.add_assoc]
  have pq : u.rip = atByte c.d.a.entry 215 := rfl
  apply one.append (ys := [ev c.d.a 215])
  refine quiet (i := 62) (op := ⟨.jcc .ne 17,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .ne u.flags = decide (¬ (x.toNat = 32)) := by
    apply Bool.eq_iff_iff.mpr
    simp [u,tested,Cc.eval,carry,zeroFlag,← BitVec.toNat_inj] <;> omega
  by_cases ok : x.toNat = 32
  · rw [jccNotTaken u h.running _ _ _ (by simp [cf,ok]),if_pos ok,pq]
    simp [u,tested,atByte,BitVec.add_assoc]
  · have delta : u.rip + 2#64 + 17 = atByte c.d.a.entry 234 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken u h.running _ _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_neg ok]
    rfl

end Quic.CheckEvent.X86_64
