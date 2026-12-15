import Proofs.QuicLookupARM64Tick
import Proofs.QuicHeapAllocARM64Effect

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Address Region)
open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.HeapAlloc.ARM64 (addCarry)
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
variable {os : OS} {k : TableKind} (c : Call os k)

def delta : TableKind → Address
  | .connection => -120
  | .stream => -184

theorem destination : address c.d.b.entry 10 + delta k = c.d.b.target := by
  rw [← c.d.target,c.d.ch.entryIdentity,c.d.callee,c.d.slide,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> cases k <;> simp only [Slot.ARM64.OS.profile,Linked.entry,
    Slot.Registered.linkedEntry,delta,address] <;> bv_omega

def set (s : State) (r : BitVec 5) (v : Address) := (s.writeReg64 (.gpr r) v).advancePC
def saved := (c.s.mem.write64 c.d.b.low (reg c.s 29)).write64 (c.d.b.low+8) c.d.b.ret
def start := (((c.s.setMem (saved c)).writeReg64 .sp c.d.b.low).advancePC).setPC (address c.d.b.entry 1)
def baseArg := set (start c) 29 c.d.b.low
def outArg := set (baseArg c) 5 c.d.b.output
def handleArg := set (outArg c) 3 c.d.b.handle
def stateArg := set (handleArg c) 4 c.d.b.state
def widthArg := set (stateArg c) 6 c.d.v.stride
def spill := ((widthArg c).setMem ((saved c).write64 (c.d.b.low+16) c.d.v.stride)).advancePC
def strideArg := set (spill c) 2 (c.d.b.low+16)
def countArg := set (strideArg c) 1 (c.d.b.count k)
def tableArg := set (countArg c) 0 (c.d.b.table k)
def launch := ((tableArg c).writeReg64 .lr (c.d.b.entry+44)).setPC c.d.b.target

theorem stackAligned : c.d.b.low.toNat % 16 = 0 :=
  c.d.valid.aligned.2.2.trans (frameSize os).2

theorem allowed {i : Nat} (hi : i+8 ≤ 32) (j : Nat) (hj : j < 8) :
    mutableAt os.profile c.d.b (atByte (atByte c.d.b.low i) j) :=
  .inr (c.d.frameOffset (by rw [(frameSize os).1];omega))

theorem original : Kept c c.s := MemoryFrame.refl _ _
theorem stacked : Kept c (start c) := by
  have h : ∀ j < 8, mutableAt os.profile c.d.b (c.d.b.low + BitVec.ofNat 64 j) := by
    simpa [atByte] using allowed c (i := 0) (by decide)
  exact (MemoryFrame.word _ _ _ h).trans (MemoryFrame.word _ _ _ (allowed c (i := 8) (by decide)))
theorem spilled : Kept c (spill c) :=
  (stacked c).trans (MemoryFrame.word _ _ _ (allowed c (i := 16) (by decide)))

theorem launched : Admitted c (launch c) := by
  refine admit (spilled c) ?_ (Slot.ARM64.word_roundtrip _ _ _) c.live rfl rfl
  have str : c.d.b.stride os.profile = c.d.b.low+16 := by
    cases os <;> simp [Buffers.stride,Buffers.fp,Slot.Registered.Frame.forProfile,
      Slot.ARM64.OS.profile,Put24.Contract.Profile.stack,atByte]
  unfold Buffers.ptrs
  rw [str]
  rfl

theorem nextPC (i : Nat) (a : Address) : address a i + 4 = address a (i+1) := by
  simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

theorem run0 : Route c c.s [(c.d.b.entry,none,some (c.d.b.low,16))] (start c) := by
  have pc : c.s.pc = address c.d.b.entry 0 := by rw [c.pc];simp [address]
  have align : c.s.spAligned = true := by
    apply spAligned_of_mod
    rw [c.sp]
    have h := c.d.valid.sp
    rw [(frameSize os).1] at h
    have a := disp (base := c.d.b.low) (n := 32) (by omega)
    have b := stackAligned c
    change (atByte c.d.b.low 32).toNat % 16 = 0
    rw [a];omega
  have adj : c.s.sp + (-32#64) = c.d.b.low := by rw [c.sp];bv_omega
  have lo := c.write _ (by exact List.mem_cons_of_mem _ List.mem_cons_self) _ _
    (stackFit c (i := 0) (n := 8) (by decide) (by decide))
  simp [atByte] at lo
  have hi := c.write (c.d.b.frame os.profile) (by simp) _ _
    (stackFit c (i := 8) (n := 8) (by decide) (by decide))
  change c.s.mem.canWrite (c.d.b.low+8) 8 = true at hi
  refine tick (i := 0) (op := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-32)))
    (by cases k <;> decide) pc c.live (original c) (by cases k <;> decide +kernel) ?_ ?_
    (fun _ _ h => by cases h) ?_
  · change (c.s.pc,none,some (c.s.sp + (-32#64),16)) = (_ : Obs)
    rw [adj,c.pc]
  · change (if !c.s.spAligned then _ else _) = _
    rw [align]
    change (if !(c.s.mem.canWrite (c.s.sp + (-32#64)) 8 && c.s.mem.canWrite (c.s.sp + (-32#64) + 8) 8) then _ else _) = _
    rw [adj,lo,hi]
    change (((c.s.setMem ((c.s.mem.write64 (c.s.sp + -32#64) (reg c.s 29)).write64
      (c.s.sp + -32#64 + 8) (reg c.s 30))).writeReg64 .sp (c.s.sp + -32#64)).advancePC) = _
    unfold start saved
    rw [adj,c.link]
    simp [State.setPC,State.advancePC,State.setMem,State.writeReg64,address,c.pc]
  · intro a w h
    cases h
    simpa [atByte] using stackFit c (i := 0) (n := 16) (by decide) (by decide)

theorem moveReg (base : Address) (s : State) (d r : BitVec 5) :
    (program k base).evalInst (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr r) .LSL 0) s =
    set s d (reg s r) := by
  simp [program,Program.evalInst,execInstWithSvc,evalLogical,shiftVal,shift64,
    State.readReg,State.readReg64,State.writeReg,set,reg]

theorem run1 : Route c (start c) [(address c.d.b.entry 1,none,none)] (baseArg c) := by
  have pc : (start c).pc = address c.d.b.entry 1 := by
    simp only [start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 1) (op := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by cases k <;> decide) pc c.live
    (stacked c) (by cases k <;> decide +kernel) rfl ?_
  change set (start c) 29 (AddWithCarry64 c.d.b.low ((0 : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry]
  rw [show ((0 : BitVec 12).zeroExtend 64) = 0#64 by rfl,BitVec.add_zero];rfl

theorem run2 : Route c (baseArg c) [(address c.d.b.entry 2,none,none)] (outArg c) := by
  have pc : (baseArg c).pc = address c.d.b.entry 2 := by
    simp only [baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 2) (op := .logicalShift .W64 .ORR (.gpr 5) .xzr (.gpr 2) .LSL 0) (by cases k <;> decide) pc c.live
    (stacked c) (by cases k <;> decide +kernel) rfl ?_
  rw [moveReg,show reg (baseArg c) 2 = c.d.b.output from c.output]
  rfl

theorem run3 : Route c (outArg c) [(address c.d.b.entry 3,none,none)] (handleArg c) := by
  have pc : (outArg c).pc = address c.d.b.entry 3 := by
    simp only [outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 3) (op := .logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 1) .LSL 0) (by cases k <;> decide) pc c.live
    (stacked c) (by cases k <;> decide +kernel) rfl ?_
  rw [moveReg,show reg (outArg c) 1 = c.d.b.handle from c.input]
  rfl

theorem run4 : Route c (handleArg c) [(address c.d.b.entry 4,none,none)] (stateArg c) := by
  have pc : (handleArg c).pc = address c.d.b.entry 4 := by
    simp only [handleArg,outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 4) (op := .logicalShift .W64 .ORR (.gpr 4) .xzr (.gpr 0) .LSL 0) (by cases k <;> decide) pc c.live
    (stacked c) (by cases k <;> decide +kernel) rfl ?_
  rw [moveReg,show reg (handleArg c) 0 = c.d.b.state from c.state]
  rfl

theorem run5 : Route c (stateArg c) [(address c.d.b.entry 5,none,none)] (widthArg c) := by
  have pc : (stateArg c).pc = address c.d.b.entry 5 := by
    simp only [stateArg,handleArg,outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 5) (op := .moveWide .W64 .MOVZ (.gpr 6) (BitVec.ofNat 16 k.stride) 0) (by cases k <;> decide) pc c.live
    (stacked c) (by cases k <;> decide +kernel) rfl ?_
  have width : c.d.v.stride = BitVec.ofNat 64 k.stride := by
    rw [← c.d.layout.strideValue,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  unfold widthArg
  rw [width]
  cases k <;> rfl

theorem run6 : Route c (widthArg c) [(address c.d.b.entry 6,none,some (c.d.b.low+16,8))] (spill c) := by
  have pc : (widthArg c).pc = address c.d.b.entry 6 := by
    simp only [widthArg,stateArg,handleArg,outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine tick (i := 6) (op := .str .X64 (.gpr 6) (.Offset .sp 16)) (by cases k <;> decide) pc c.live
    (stacked c) (by cases k <;> decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_
  · change ((widthArg c).pc,none,some (c.d.b.low+16,8)) = (_ : Obs)
    rw [pc]
  · have align : (widthArg c).spAligned = true := spAligned_of_mod _ (stackAligned c)
    have h := (stacked c).writeable (c.d.b.low+16) 8
    have ok := h.trans (c.write _ (by simp) _ _
      (stackFit c (i := 16) (n := 8) (by decide) (by decide)))
    change (if !(widthArg c).spAligned then _ else _) = _
    rw [align]
    change (if !((start c).mem.canWrite (c.d.b.low+16) 8) then _ else _) = _
    rw [ok];rfl
  · intro a w h
    cases h
    exact stackFit c (i := 16) (n := 8) (by decide) (by decide)

theorem run7 : Route c (spill c) [(address c.d.b.entry 7,none,none)] (strideArg c) := by
  have pc : (spill c).pc = address c.d.b.entry 7 := by
    simp only [spill,widthArg,stateArg,handleArg,outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 7) (op := .addSubImm .W64 .ADD (.gpr 2) .sp 16 false) (by cases k <;> decide) pc c.live
    (spilled c) (by cases k <;> decide +kernel) rfl ?_
  change set (spill c) 2 (AddWithCarry64 c.d.b.low ((16 : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry]
  rfl

theorem run8 : Route c (strideArg c) [(address c.d.b.entry 8,none,none)] (countArg c) := by
  have pc : (strideArg c).pc = address c.d.b.entry 8 := by
    simp only [strideArg,spill,widthArg,stateArg,handleArg,outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 8) (op := .addSubImm .W64 .ADD (.gpr 1) (.gpr 4) (BitVec.ofNat 12 k.countField) false) (by cases k <;> decide) pc c.live
    (spilled c) (by cases k <;> decide +kernel) rfl ?_
  change set (strideArg c) 1 (AddWithCarry64 c.d.b.state (((BitVec.ofNat 12 k.countField) : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry]
  cases k <;> rfl

theorem run9 : Route c (countArg c) [(address c.d.b.entry 9,none,none)] (tableArg c) := by
  have pc : (countArg c).pc = address c.d.b.entry 9 := by
    simp only [countArg,strideArg,spill,widthArg,stateArg,handleArg,outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 9) (op := .addSubImm .W64 .ADD (.gpr 0) (.gpr 4) (BitVec.ofNat 12 k.tableField) false) (by cases k <;> decide) pc c.live
    (spilled c) (by cases k <;> decide +kernel) rfl ?_
  change set (countArg c) 0 (AddWithCarry64 c.d.b.state (((BitVec.ofNat 12 k.tableField) : BitVec 12).zeroExtend 64) false).1 = _
  rw [addCarry]
  cases k <;> rfl

theorem run10 : Route c (tableArg c) [(address c.d.b.entry 10,none,none)] (launch c) := by
  have pc : (tableArg c).pc = address c.d.b.entry 10 := by
    simp only [tableArg,countArg,strideArg,spill,widthArg,stateArg,handleArg,outArg,baseArg,start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,address,BitVec.add_assoc] <;> rfl
  refine quiet (i := 10) (op := .bl (delta k)) (by cases k <;> decide) pc c.live
    (spilled c) (by cases k <;> decide +kernel) rfl ?_
  change ((tableArg c).writeReg64 .lr ((tableArg c).pc+4)).setPC ((tableArg c).pc + delta k) = _
  rw [pc,destination,nextPC];rfl

def setup (b : Buffers) : List Obs :=
  let idle := fun (i : Address) => (b.entry + i,none,none)
  [(b.entry,none,some (b.low,16)),idle 4,idle 8,idle 12,idle 16,idle 20,
   (b.entry+24,none,some (b.low+16,8)),idle 28,idle 32,idle 36,idle 40]

theorem setupRun : Route c c.s (setup c.d.b) (launch c) :=
  .cons (run0 c) (.cons (run1 c) (.cons (run2 c) (.cons (run3 c) (.cons (run4 c)
    (.cons (run5 c) (.cons (run6 c) (.cons (run7 c) (.cons (run8 c)
      (.cons (run9 c) (run10 c))))))))))

end Quic.Lookup.ARM64
