import Proofs.QuicOnStreamResetARM64Admit

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.Lookup.ARM64 (reg)
open Quic.HeapAlloc.ARM64 (addCarry)
set_option linter.unusedSimpArgs false
variable (c)

theorem destination : address c.d.entry 8 + (-46336) = c.d.d.b.entry := by
  rw [← c.d.d.pc,c.d.d.l.entryIdentity,c.d.d.origin,c.d.slide,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> simp only [Slot.ARM64.OS.profile,Linked.entry,Lookup.Linked.entry,address] <;> bv_omega

theorem baseEq : c.d.base = c.d.d.b.low+32 := by cases os <;> rfl
theorem outputEq : c.d.d.b.output = c.d.base+16 := by
  rw [c.loans.out];cases os <;> rfl
theorem linkEq : c.d.d.b.ret = c.d.entry+36 := by
  rw [childReturn]
  cases os <;> change c.d.entry+32+4 = _ <;> rw [BitVec.add_assoc] <;> rfl

def set (s : State) (r : BitVec 5) (v : Address) := (s.writeReg64 (.gpr r) v).advancePC
def saved := (c.s.mem.write64 c.d.base (reg c.s 29)).write64 (c.d.base+8) c.d.ret
def start := (((c.s.setMem (saved c)).writeReg64 .sp c.d.base).advancePC).setPC (address c.d.entry 1)
def baseArg := set (start c) 29 c.d.base
def parked := ((baseArg c).setMem ((saved c).write64 (c.d.base+32) c.d.event)).advancePC
def eventArg := set (parked c) 9 c.d.event
def stateArg := set (eventArg c) 0 c.d.d.b.state
def spill := ((stateArg c).setMem ((parked c).mem.write64 (c.d.base+24) c.d.d.b.state)).advancePC
def handleArg := set (spill c) 1 (c.d.event+16)
def outArg := set (handleArg c) 2 (c.d.base+16)
def launch := ((outArg c).writeReg64 .lr (c.d.entry+36)).setPC c.d.d.b.entry

theorem stackAligned : c.d.base.toNat % 16 = 0 := by
  rw [c.loans.baseNat]
  have a := c.d.d.valid.aligned.2.2
  have n : (c.d.d.b.stack os.profile).size = 32 := by cases os <;> rfl
  have z : os.profile.stack = 0 := by cases os <;> rfl
  have sz : ownSize os.profile = 48 := by cases os <;> rfl
  omega

theorem stackFit {i n : Nat} (hi : i+n ≤ 48) :
    inside c.d.frame (atByte c.d.base i) n := by
  apply c.loans.localFit
  have z : os.profile.stack = 0 := by cases os <;> rfl
  have sz : ownSize os.profile = 48 := by cases os <;> rfl
  omega

theorem allowed {i : Nat} (hi : i+8 ≤ 48) (j : Nat) (hj : j < 8) :
    c.d.frame.Contains (atByte (atByte c.d.base i) j) := by
  apply c.loans.localByte
  have z : os.profile.stack = 0 := by cases os <;> rfl
  have sz : ownSize os.profile = 48 := by cases os <;> rfl
  omega

theorem original : Private c c.s := MemoryFrame.refl _ _
theorem stacked : Private c (start c) := by
  have h : ∀ j < 8, c.d.frame.Contains (c.d.base + BitVec.ofNat 64 j) := by
    simpa [atByte] using allowed c (i := 0) (by decide)
  exact (MemoryFrame.word _ _ _ h).trans (MemoryFrame.word _ _ _ (allowed c (i := 8) (by decide)))
theorem parkedPrivate : Private c (parked c) :=
  (stacked c).trans (MemoryFrame.word _ _ _ (allowed c (i := 32) (by decide)))
theorem spilled : Private c (spill c) :=
  (parkedPrivate c).trans (MemoryFrame.word _ _ _ (allowed c (i := 24) (by decide)))

theorem ready : Ready c (launch c) := by
  refine ⟨spilled c,rfl,c.live,baseEq c,rfl,?_,(outputEq c).symm,(linkEq c).symm⟩
  exact c.d.handle.symm

theorem nextPC (i : Nat) (a : Address) : address a i + 4 = address a (i+1) := by
  simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

theorem run0 : Route c c.s [(c.d.entry,none,some (c.d.base,16))] (start c) := by
  have pc : c.s.pc = address c.d.entry 0 := by rw [c.pc];simp [address]
  have align : c.s.spAligned = true := by
    apply spAligned_of_mod
    rw [c.sp]
    have h := c.loans.stack
    simp only [Data.stack] at h
    have base := c.loans.baseNat
    have sz : ownSize os.profile = 48 := by cases os <;> rfl
    have a := disp (base := c.d.base) (n := 48) (by omega)
    have b := stackAligned c
    change (atByte c.d.base 48).toNat % 16 = 0
    rw [a];omega
  have adj : c.s.sp + (-48#64) = c.d.base := by rw [c.sp];bv_omega
  have lo := c.write c.d.frame (by simp) _ _
    (stackFit c (i := 0) (n := 8) (by decide))
  simp [atByte] at lo
  have hi := c.write c.d.frame (by simp) _ _
    (stackFit c (i := 8) (n := 8) (by decide))
  change c.s.mem.canWrite (c.d.base+8) 8 = true at hi
  refine tick (i := 0) (op := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-48)))
    (by decide) pc c.live (Private.kept (original c)) (by decide +kernel) ?_ ?_
    (fun _ _ h => by cases h) ?_
  · change (c.s.pc,none,some (c.s.sp + (-48#64),16)) = (_ : Obs)
    rw [adj,c.pc]
  · change (if !c.s.spAligned then _ else _) = _
    rw [align]
    change (if !(c.s.mem.canWrite (c.s.sp + (-48#64)) 8 && c.s.mem.canWrite (c.s.sp + (-48#64) + 8) 8) then _ else _) = _
    rw [adj,lo,hi]
    change (((c.s.setMem ((c.s.mem.write64 (c.s.sp + -48#64) (reg c.s 29)).write64
      (c.s.sp + -48#64 + 8) (reg c.s 30))).writeReg64 .sp (c.s.sp + -48#64)).advancePC) = _
    unfold start saved
    rw [adj,c.link]
    simp [State.setPC,State.advancePC,State.setMem,State.writeReg64,address,c.pc]
  · intro a w h
    cases h
    left
    simpa [atByte] using stackFit c (i := 0) (n := 16) (by decide)

theorem moveReg (base : Address) (s : State) (d r : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr r) .LSL 0) s =
    set s d (reg s r) := by
  simp [program,Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,
    State.readReg,State.readReg64,State.writeReg,set,reg]

theorem run1 : Route c (start c) [(address c.d.entry 1,none,none)] (baseArg c) := by
  have pc : (start c).pc = address c.d.entry 1 := by
    simp only [start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 1) (op := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by decide) pc c.live
    (Private.kept (stacked c)) (by decide +kernel) rfl ?_
  change set (start c) 29 (AddWithCarry64 c.d.base ((0 : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry]
  rw [show ((0 : BitVec 12).zeroExtend 64) = 0#64 by rfl,BitVec.add_zero];rfl

theorem run2 : Route c (baseArg c) [(address c.d.entry 2,none,some (c.d.base+32,8))] (parked c) := by
  have pc : (baseArg c).pc = address c.d.entry 2 := by
    simp only [baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine tick (i := 2) (op := .str .X64 (.gpr 0) (.Offset .sp 32)) (by decide) pc c.live
    (Private.kept (stacked c)) (by decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_
  · change ((baseArg c).pc,none,some (c.d.base+32,8)) = (_ : Obs)
    rw [pc]
  · have align : (baseArg c).spAligned = true := spAligned_of_mod _ (stackAligned c)
    have h := (stacked c).writeable (c.d.base+32) 8
    have ok := h.trans (c.write _ (by simp) _ _
      (stackFit c (i := 32) (n := 8) (by decide)))
    change (if !(baseArg c).spAligned then _ else _) = _
    rw [align]
    change (if !((start c).mem.canWrite (c.d.base+32) 8) then _ else _) = _
    rw [ok]
    change ((baseArg c).setMem ((saved c).write64 (c.d.base+32) (reg (baseArg c) 0))).advancePC = _
    rw [show reg (baseArg c) 0 = c.d.event from c.event];rfl
  · intro a w h
    cases h
    left
    exact stackFit c (i := 32) (n := 8) (by decide)

theorem run3 : Route c (parked c) [(address c.d.entry 3,none,none)] (eventArg c) := by
  have pc : (parked c).pc = address c.d.entry 3 := by
    simp only [parked,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 3) (op := .logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 0) .LSL 0) (by decide) pc c.live
    (Private.kept (parkedPrivate c)) (by decide +kernel) rfl ?_
  rw [moveReg,show reg (parked c) 0 = c.d.event from c.event]
  rfl

theorem run4 : Route c (eventArg c) [(address c.d.entry 4,none,none)] (stateArg c) := by
  have pc : (eventArg c).pc = address c.d.entry 4 := by
    simp only [eventArg,parked,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 4) (op := .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 1) .LSL 0) (by decide) pc c.live
    (Private.kept (parkedPrivate c)) (by decide +kernel) rfl ?_
  rw [moveReg,show reg (eventArg c) 1 = c.d.d.b.state from c.state]
  rfl

theorem run5 : Route c (stateArg c) [(address c.d.entry 5,none,some (c.d.base+24,8))] (spill c) := by
  have pc : (stateArg c).pc = address c.d.entry 5 := by
    simp only [stateArg,eventArg,parked,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine tick (i := 5) (op := .str .X64 (.gpr 0) (.Offset .sp 24)) (by decide) pc c.live
    (Private.kept (parkedPrivate c)) (by decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_
  · change ((stateArg c).pc,none,some (c.d.base+24,8)) = (_ : Obs)
    rw [pc]
  · have align : (stateArg c).spAligned = true := spAligned_of_mod _ (stackAligned c)
    have h := (parkedPrivate c).writeable (c.d.base+24) 8
    have ok := h.trans (c.write _ (by simp) _ _
      (stackFit c (i := 24) (n := 8) (by decide)))
    change (if !(stateArg c).spAligned then _ else _) = _
    rw [align]
    change (if !((parked c).mem.canWrite (c.d.base+24) 8) then _ else _) = _
    rw [ok];rfl
  · intro a w h
    cases h
    left
    exact stackFit c (i := 24) (n := 8) (by decide)

theorem run6 : Route c (spill c) [(address c.d.entry 6,none,none)] (handleArg c) := by
  have pc : (spill c).pc = address c.d.entry 6 := by
    simp only [spill,stateArg,eventArg,parked,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 6) (op := .addSubImm .W64 .ADD (.gpr 1) (.gpr 9) 16 false) (by decide) pc c.live
    (Private.kept (spilled c)) (by decide +kernel) rfl ?_
  change set (spill c) 1 (AddWithCarry64 c.d.event ((16 : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry]
  rfl

theorem run7 : Route c (handleArg c) [(address c.d.entry 7,none,none)] (outArg c) := by
  have pc : (handleArg c).pc = address c.d.entry 7 := by
    simp only [handleArg,spill,stateArg,eventArg,parked,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 7) (op := .addSubImm .W64 .ADD (.gpr 2) .sp 16 false) (by decide) pc c.live
    (Private.kept (spilled c)) (by decide +kernel) rfl ?_
  change set (handleArg c) 2 (AddWithCarry64 c.d.base ((16 : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry]
  rfl

theorem run8 : Route c (outArg c) [(address c.d.entry 8,none,none)] (launch c) := by
  have pc : (outArg c).pc = address c.d.entry 8 := by
    simp only [outArg,handleArg,spill,stateArg,eventArg,parked,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 8) (op := .bl ((-46336))) (by decide) pc c.live
    (Private.kept (spilled c)) (by decide +kernel) rfl ?_
  change ((outArg c).writeReg64 .lr ((outArg c).pc+4)).setPC ((outArg c).pc + (-46336)) = _
  rw [pc,destination,nextPC];rfl

def setup (d : Data p) : List Obs :=
  let idle := fun (i : Address) => (d.entry+i,none,none)
  [(d.entry,none,some (d.base,16)),idle 4,(d.entry+8,none,some (d.base+32,8)),idle 12,idle 16,
    (d.entry+20,none,some (d.base+24,8)),idle 24,idle 28,idle 32]

theorem setupRun : Route c c.s (setup c.d) (launch c) :=
  .cons (run0 c) (.cons (run1 c) (.cons (run2 c) (.cons (run3 c)
    (.cons (run4 c) (.cons (run5 c) (.cons (run6 c) (.cons (run7 c) (run8 c))))))))

end Quic.OnStreamReset.ARM64
