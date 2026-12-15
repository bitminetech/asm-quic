import Proofs.QuicConnDeadlineARM64Stack
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)

open Quic.StreamDropRx.ARM64 (spAligned_of_mod)
open Quic.HeapAlloc.ARM64 (addCarry)
variable (c)

def first := spill c (spill c c.s.mem 0 (reg c.s 29)) 8 c.d.ret
def second := spill c (spill c (first c) 16 (reg c.s 19)) 24 (reg c.s 20)
def third := spill c (spill c (second c) 32 (reg c.s 21)) 40 (reg c.s 22)

def a1 := (((c.s.setMem (first c)).writeReg64 .sp c.d.base).advancePC).setPC (c.d.entry+4)
def a2 := set (a1 c) 29 c.d.base
def a3 := ((a2 c).setMem (second c)).advancePC
def a4 := ((a3 c).setMem (third c)).advancePC
def a5 := set (a4 c) 19 c.d.conn
def a6 := set (a5 c) 20 c.d.node
def a7 := set (a6 c) 21 c.d.wake

theorem stacked1 : Kept c (a1 c) :=
  (spillFrame c _ _ 0 (by decide)).trans (spillFrame c _ _ 8 (by decide))

theorem stacked3 : Kept c (a3 c) :=
  ((stacked1 c).trans (spillFrame c _ _ 16 (by decide))).trans (spillFrame c _ _ 24 (by decide))

theorem stacked4 : Kept c (a4 c) :=
  ((stacked3 c).trans (spillFrame c _ _ 32 (by decide))).trans (spillFrame c _ _ 40 (by decide))

theorem stackAligned : c.d.base.toNat % 16 = 0 := by
  have h := c.loans.base
  cases os <;> exact h

theorem grant (h : Kept c s) (i : Nat) (hi : i+8 ≤ 64) :
    s.mem.canWrite (atByte c.d.base i) 8 = true :=
  (h.writeable _ _).trans (c.write _ _ (.inl (localFit c hi)))

theorem start : Route c c.s [(c.d.entry+0,none,some (c.d.base,16))] (a1 c) := by
  have pc : c.s.pc = address c.d.entry 0 := by rw [c.pc];exact (BitVec.add_zero _).symm
  have align : c.s.spAligned = true := by
    apply spAligned_of_mod
    rw [c.sp]
    have ht : c.d.base.toNat+64 < 2^64 := by
      have h := c.loans.stack
      cases os <;> exact h
    have ha := stackAligned c
    change (atByte c.d.base 64).toNat % 16 = 0
    rw [disp ht];omega
  have adj : c.s.sp + (-64#64) = c.d.base := by rw [c.sp];bv_omega
  have f : Kept c c.s := MemoryFrame.refl _ _
  have lo := grant c f 0 (by decide)
  simp [atByte] at lo
  have hi : c.s.mem.canWrite (c.d.base+8) 8 = true := grant c f 8 (by decide)
  refine tick (i := 0) (op := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64)))
    (by decide) pc c.live f (by decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_
  · change (c.s.pc,none,some (c.s.sp + (-64#64),16)) = (_ : Obs)
    rw [adj,c.pc];simp
  · change (if !c.s.spAligned then _ else _) = _
    rw [align]
    change (if !(c.s.mem.canWrite (c.s.sp + (-64#64)) 8 && c.s.mem.canWrite (c.s.sp + (-64#64) + 8) 8) then _ else _) = _
    rw [adj,lo,hi]
    change (((c.s.setMem ((c.s.mem.write64 (c.s.sp + -64#64) (reg c.s 29)).write64
      (c.s.sp + -64#64 + 8) (reg c.s 30))).writeReg64 .sp (c.s.sp + -64#64)).advancePC) = _
    rw [adj,c.link]
    simp only [a1,first,spill,atByte,State.setPC,State.advancePC,State.writeReg64,
      State.setMem,c.pc,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    rfl
  · intro a w eq;cases eq
    simpa [atByte] using localFit c (i := 0) (n := 16) (by decide)

theorem setFP : Route c (a1 c) [(c.d.entry+4,none,none)] (a2 c) := by
  refine quiet (i := 1) (op := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by decide) rfl
    c.live (stacked1 c) (by decide +kernel) rfl ?_
  change set (a1 c) 29 (AddWithCarry64 c.d.base ((0 : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry,show ((0 : BitVec 12).zeroExtend 64) = 0#64 by rfl,BitVec.add_zero];rfl

theorem save2 : Route c (a2 c) [(c.d.entry+8,none,some (c.d.base+16,16))] (a3 c) := by
  have pc : (a2 c).pc = c.d.entry+8 := by
    simp only [a2,a1,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,BitVec.add_assoc];rfl
  refine tick (i := 2) (op := .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16))
    (by decide) pc c.live (stacked1 c) (by decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_
  · change ((a2 c).pc,none,some (c.d.base+16,16)) = (_ : Obs);rw [pc]
  · have f : Kept c (a2 c) := stacked1 c
    have align : (a2 c).spAligned = true := spAligned_of_mod _ (stackAligned c)
    have lo : (a2 c).mem.canWrite (c.d.base+16) 8 = true := grant c f 16 (by decide)
    have hi : (a2 c).mem.canWrite (c.d.base+24) 8 = true := grant c f 24 (by decide)
    change (if !(a2 c).spAligned then _ else _) = _
    rw [align]
    change (if !((a2 c).mem.canWrite (c.d.base+16) 8 && (a2 c).mem.canWrite (c.d.base+16+8) 8) then _ else _) = _
    have add : c.d.base+16+8 = c.d.base+24 := by rw [BitVec.add_assoc];rfl
    rw [add,lo,hi]
    change ((a2 c).setMem (((a2 c).mem.write64 (c.d.base+16) (reg c.s 19)).write64
      (c.d.base+16+8) (reg c.s 20))).advancePC = _
    rw [add];rfl
  · intro a w eq;cases eq;exact localFit c (i := 16) (by decide)

theorem save3 : Route c (a3 c) [(c.d.entry+12,none,some (c.d.base+32,16))] (a4 c) := by
  have pc : (a3 c).pc = c.d.entry+12 := by
    simp only [a3,a2,a1,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,BitVec.add_assoc];rfl
  refine tick (i := 3) (op := .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32))
    (by decide) pc c.live (stacked3 c) (by decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_
  · change ((a3 c).pc,none,some (c.d.base+32,16)) = (_ : Obs);rw [pc]
  · have f : Kept c (a3 c) := stacked3 c
    have align : (a3 c).spAligned = true := spAligned_of_mod _ (stackAligned c)
    have lo : (a3 c).mem.canWrite (c.d.base+32) 8 = true := grant c f 32 (by decide)
    have hi : (a3 c).mem.canWrite (c.d.base+40) 8 = true := grant c f 40 (by decide)
    change (if !(a3 c).spAligned then _ else _) = _
    rw [align]
    change (if !((a3 c).mem.canWrite (c.d.base+32) 8 && (a3 c).mem.canWrite (c.d.base+32+8) 8) then _ else _) = _
    have add : c.d.base+32+8 = c.d.base+40 := by rw [BitVec.add_assoc];rfl
    rw [add,lo,hi]
    change ((a3 c).setMem (((a3 c).mem.write64 (c.d.base+32) (reg c.s 21)).write64
      (c.d.base+32+8) (reg c.s 22))).advancePC = _
    rw [add];rfl
  · intro a w eq;cases eq;exact localFit c (i := 32) (by decide)

theorem move4 : Route c (a4 c) [(c.d.entry+16,none,none)] (a5 c) := by
  have pc : (a4 c).pc = c.d.entry+16 := by
    simp only [a4,a3,a2,a1,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,BitVec.add_assoc];rfl
  refine quiet (i := 4) (op := .logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0)
    (by decide) pc c.live (stacked4 c) (by decide +kernel) rfl ?_
  rw [moveReg,show reg (a4 c) 0 = c.d.conn from c.conn]
  rfl

theorem move5 : Route c (a5 c) [(c.d.entry+20,none,none)] (a6 c) := by
  have pc : (a5 c).pc = c.d.entry+20 := by
    simp only [a5,a4,a3,a2,a1,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,BitVec.add_assoc];rfl
  refine quiet (i := 5) (op := .logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0)
    (by decide) pc c.live (stacked4 c) (by decide +kernel) rfl ?_
  rw [moveReg,show reg (a5 c) 1 = c.d.node from c.node]
  rfl

theorem move6 : Route c (a6 c) [(c.d.entry+24,none,none)] (a7 c) := by
  have pc : (a6 c).pc = c.d.entry+24 := by
    simp only [a6,a5,a4,a3,a2,a1,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,BitVec.add_assoc];rfl
  refine quiet (i := 6) (op := .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0)
    (by decide) pc c.live (stacked4 c) (by decide +kernel) rfl ?_
  rw [moveReg,show reg (a6 c) 2 = c.d.wake from c.wakePtr]
  rfl

theorem setup : Route c c.s ((block c.d.toArgs 8).take 7) (a7 c) :=
  .cons (start c) (.cons (setFP c) (.cons (save2 c) (.cons (save3 c)
    (.cons (move4 c) (.cons (move5 c) (move6 c))))))

theorem prepared : Flow c (a7 c) (c.d.entry+28) c.d.prior := by
  refine ⟨⟨stacked4 c,c.live,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,rfl,?_⟩
  · rfl
  · intro r hi n m
    have n19 : r ≠ 19#5 := by intro eq;subst r;contradiction
    have n20 : r ≠ 20#5 := by intro eq;subst r;contradiction
    have n21 : r ≠ 21#5 := by intro eq;subst r;contradiction
    have n29 : r ≠ 29#5 := by exact n
    simp [a7,a6,a5,a4,a3,a2,a1,set,State.writeReg64,State.advancePC,State.setPC,State.setMem,
      RegFile.read,RegFile.write,n19,n20,n21,n29]
  · change peek c (third c) 0 = _
    simp (disch := decide) only [third,second,first,peekSelf,peekOther]
  · change peek c (third c) 8 = _
    simp (disch := decide) only [third,second,first,peekSelf,peekOther]
  · change peek c (third c) 16 = _
    simp (disch := decide) only [third,second,first,peekSelf,peekOther]
  · change peek c (third c) 24 = _
    simp (disch := decide) only [third,second,first,peekSelf,peekOther]
  · change peek c (third c) 32 = _
    simp (disch := decide) only [third,second,first,peekSelf,peekOther]
  · change peek c (third c) 40 = _
    simp (disch := decide) only [third,second,first,peekSelf]
  · simp only [a7,a6,a5,a4,a3,a2,a1,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,
      BitVec.add_assoc];rfl
  · change (third c).read64 c.d.wake = _
    simp (disch := decide) only [third,second,first,wakeOther,c.prior]

end Quic.ConnDeadline.ARM64
