import Proofs.QuicV3X86_64Start
import Proofs.QuicVgetX86_64

namespace Quic.V3.X86_64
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
variable {vs : List Address} {i k j : Nat}

open Quic.Vget.X86_64 (carry allOnes)
def tested (s : Cpu) (x y : Address) := {s with flags := Flags.sub .q x y s.flags,rip := s.rip+3}
def checked (s : Cpu) (x y pc : Address) := {tested s x y with rip := pc}

theorem Live.checkedAt (h : Live c s vs) (x y pc : Address) : Live c (checked s x y pc) vs :=
  ⟨h.kept,h.written,h.running,h.sp,h.amb,h.saved⟩

theorem canonicalCode (c : Call os) {i : Nat} (hi : i < 105) :
    canonical (atByte c.d.a.entry i) = true :=
  c.canon (c.d.a.code os.profile) (by simp) _
    (member (i := i) (c.d.text _ (by simp)).1 (by rw [codeWidth];exact hi))

private theorem jccTaken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val)
    (yes : c.eval s.flags = true) (valid : canonical (s.rip + 2#64 + d) = true) :
    X86.step ⟨.jcc c d, 2⟩ s = {s with rip := s.rip + 2#64 + d} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, yes, valid]

private theorem jccNotTaken (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val)
    (no : c.eval s.flags = false) :
    X86.step ⟨.jcc c d, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, no]


theorem cursorTest (h : Live c s vs) (pc : s.rip = atByte c.d.a.entry 13)
    {x y : Address} (left : s.regs.r10 = x) (right : s.regs.rsi = y) :
    Route c s [ev c.d.a 13,ev c.d.a 16]
      (checked s x y (atByte c.d.a.entry (if y.toNat ≤ x.toNat then 99 else 18))) := by
  have one : Route c s [ev c.d.a 13] (tested s x y) := by
    refine quiet (i := 3) (op := ⟨.bin .cmp .q (.reg .r10) (.reg .rsi),3⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,left,right]
  have pq : (tested s x y).rip = atByte c.d.a.entry 16 := by
    change s.rip+3 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 16])
  refine quiet (i := 4) (op := ⟨.jcc .ae 81,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .ae (tested s x y).flags = decide (y.toNat ≤ x.toNat) := by
    by_cases h : x.toNat < y.toNat
    · simp [tested,Cc.eval,carry,h,Nat.not_le.mpr h]
    · simp [tested,Cc.eval,carry,h,Nat.le_of_not_lt h]
  by_cases ok : y.toNat ≤ x.toNat
  · have delta : (tested s x y).rip + 2#64 + 81 = atByte c.d.a.entry 99 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken (tested s x y) h.running _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken (tested s x y) h.running _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [checked,atByte,BitVec.add_assoc]

theorem roomTest (h : Live c s vs) (pc : s.rip = atByte c.d.a.entry 44)
    {x y : Address} (left : s.regs.rax = x) (right : s.regs.r8 = y) :
    Route c s [ev c.d.a 44,ev c.d.a 47]
      (checked s x y (atByte c.d.a.entry (if x.toNat < y.toNat then 99 else 49))) := by
  have one : Route c s [ev c.d.a 44] (tested s x y) := by
    refine quiet (i := 12) (op := ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,left,right]
  have pq : (tested s x y).rip = atByte c.d.a.entry 47 := by
    change s.rip+3 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 47])
  refine quiet (i := 13) (op := ⟨.jcc .b 50,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .b (tested s x y).flags = decide (x.toNat < y.toNat) := by
    by_cases h : x.toNat < y.toNat
    · simp [tested,Cc.eval,carry,h,Nat.not_le.mpr h]
    · simp [tested,Cc.eval,carry,h,Nat.le_of_not_lt h]
  by_cases ok : x.toNat < y.toNat
  · have delta : (tested s x y).rip + 2#64 + 50 = atByte c.d.a.entry 99 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken (tested s x y) h.running _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken (tested s x y) h.running _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [checked,atByte,BitVec.add_assoc]

theorem innerTest (h : Live c s vs) (pc : s.rip = atByte c.d.a.entry 59)
    {x y : Address} (left : s.regs.r10 = x) (right : s.regs.r8 = y) :
    Route c s [ev c.d.a 59,ev c.d.a 62]
      (checked s x y (atByte c.d.a.entry (if y.toNat ≤ x.toNat then 81 else 64))) := by
  have one : Route c s [ev c.d.a 59] (tested s x y) := by
    refine quiet (i := 17) (op := ⟨.bin .cmp .q (.reg .r10) (.reg .r8),3⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [tested,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,allOnes,left,right]
  have pq : (tested s x y).rip = atByte c.d.a.entry 62 := by
    change s.rip+3 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  apply one.append (ys := [ev c.d.a 62])
  refine quiet (i := 18) (op := ⟨.jcc .ae 17,2⟩) (by decide) pq h.running h.kept rfl rfl ?_
  have cf : Cc.eval .ae (tested s x y).flags = decide (y.toNat ≤ x.toNat) := by
    by_cases h : x.toNat < y.toNat
    · simp [tested,Cc.eval,carry,h,Nat.not_le.mpr h]
    · simp [tested,Cc.eval,carry,h,Nat.le_of_not_lt h]
  by_cases ok : y.toNat ≤ x.toNat
  · have delta : (tested s x y).rip + 2#64 + 17 = atByte c.d.a.entry 81 := by
      rw [pq];simp [atByte,BitVec.add_assoc]
    rw [jccTaken (tested s x y) h.running _ _ (by simp [cf,ok]) (by rw [delta];exact canonicalCode c (by decide)),delta,if_pos ok]
    rfl
  · rw [jccNotTaken (tested s x y) h.running _ _ (by simp [cf,ok]),if_neg ok,pq]
    simp [checked,atByte,BitVec.add_assoc]

end Quic.V3.X86_64
