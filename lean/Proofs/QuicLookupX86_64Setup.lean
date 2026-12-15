import Proofs.QuicLookupX86_64Tick

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
variable {os : OS} {k : TableKind} (c : Call os k)

def delta : TableKind → Val
  | .connection => -91
  | .stream => -171

theorem destination : c.d.b.entry + 38 + 5 + delta k = c.d.b.target := by
  rw [← c.d.target,c.d.ch.entryIdentity,c.d.callee,c.d.slide,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> cases k <;>
    simp only [Slot.X86_64.OS.profile,Linked.entry,Slot.Registered.linkedEntry,delta] <;> bv_omega

theorem stackFit {i : Nat} (hi : i+8 ≤ 16) :
    inside (c.d.b.frame os.profile) (atByte c.d.b.low i) 8 := by
  have h := c.d.valid.sp
  rw [(stackSize os).1] at h
  unfold inside
  rw [disp (by omega)]
  simp only [Buffers.frame,(stackSize os).1]
  omega

theorem allowed {i : Nat} (hi : i+8 ≤ 16) (j : Nat) (hj : j < 8) :
    mutableAt os.profile c.d.b (atByte (atByte c.d.b.low i) j) :=
  .inr (c.d.frameOffset (by rw [(stackSize os).1];omega))

def start : Cpu :=
  {c.s with regs := {c.s.regs with rsp := c.d.b.low+8}, flags := Flags.sub .q c.s.regs.rsp 8 c.s.flags, rip := c.d.b.entry+4}
def outArg : Cpu := {start c with regs := {(start c).regs with r9 := c.d.b.output},rip := c.d.b.entry+7}
def handleArg : Cpu := {outArg c with regs := {(outArg c).regs with rcx := c.d.b.handle},rip := c.d.b.entry+10}
def stateArg : Cpu := {handleArg c with regs := {(handleArg c).regs with r8 := c.d.b.state},rip := c.d.b.entry+13}
def spill : Cpu :=
  {stateArg c with mem := c.s.mem.writeSize .q (c.d.b.low+8) c.d.v.stride,rip := c.d.b.entry+21}
def strideArg : Cpu := {spill c with regs := {(spill c).regs with rdx := c.d.b.low+8},rip := c.d.b.entry+24}
def countArg : Cpu := {strideArg c with regs := {(strideArg c).regs with rsi := c.d.b.count k},rip := c.d.b.entry+31}
def tableArg : Cpu := {countArg c with regs := {(countArg c).regs with rdi := c.d.b.table k},rip := c.d.b.entry+38}
def launch : Cpu :=
  {tableArg c with regs := {(tableArg c).regs with rsp := c.d.b.low}, mem := (spill c).mem.writeSize .q c.d.b.low (c.d.b.entry+43),rip := c.d.b.target}

theorem original : Kept c c.s := MemoryFrame.refl _ _
theorem spilled : Kept c (spill c) :=
  MemoryFrame.word _ _ _ (allowed c (i := 8) (by decide))

theorem pushed :
    MemoryFrame (fun x => (Region.mk c.d.b.low 8).Contains x) (spill c).mem (launch c).mem := by
  have v := c.d.valid.sp
  rw [(stackSize os).1] at v
  exact MemoryFrame.word _ _ _ (fun i hi => member (r := ⟨c.d.b.low,8⟩)
    (by unfold Region.Valid;simp;omega) hi)

theorem kept : Kept c (launch c) := by
  apply (spilled c).trans
  apply (pushed c).weaken
  intro x hx
  right
  unfold Region.Contains at *
  simp only [Buffers.frame,(stackSize os).1] at *
  omega

theorem launched : Admitted c (launch c) := by
  refine admit (kept c) ?_ ?_ c.live rfl (Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _)
  · have str : c.d.b.stride os.profile = c.d.b.low+8 := by
      cases os <;> simp [Buffers.stride,Buffers.fp,Slot.Registered.Frame.forProfile,
        Slot.X86_64.OS.profile,Put24.Contract.Profile.stack,atByte]
    unfold Buffers.ptrs
    rw [str]
    rfl
  · rw [(pushed c).read64]
    · exact Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _
    · intro i hi
      have h := c.d.valid.sp
      rw [(stackSize os).1] at h
      change ¬(Region.mk c.d.b.low 8).Contains (atByte (atByte c.d.b.low 8) i)
      have a := disp (base := c.d.b.low) (n := 8) (by omega)
      unfold Region.Contains
      rw [disp (by rw [a];omega),a]
      simp

def setup (b : Buffers) : List Obs :=
  let idle := fun (i : Address) => (b.entry + i,none,none)
  [idle 0,idle 4,idle 7,idle 10,(b.entry+13,none,some (b.low+8,8)),
   idle 21,idle 24,idle 31,(b.entry+38,none,some (b.low,8))]

theorem mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem run0 : Route c c.s [(c.d.b.entry+0,none,none)] (start c) := by
  have pc : c.s.rip = addr c.d.b.entry (off k ⟨0,by cases k <;> decide⟩) := by
    rw [c.pc]; cases k <;> exact (BitVec.add_zero _).symm
  have a := quiet (i := 0) (op := ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩)
    (t := start c) (by cases k <;> decide) pc c.live (original c) (by cases k <;> rfl) rfl
  rw [← pc,c.pc] at a
  rw [show c.d.b.entry+0 = c.d.b.entry by simp]
  apply a
  have sp : c.s.regs.rsp - 8#64 = c.d.b.low+8#64 := by rw [c.sp];bv_omega
  simp [start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,Regs.get,
    Regs.set,Value.trunc,Size.mask,mask,Flags.subResult,c.pc,sp]

theorem run1 : Route c (start c) [(c.d.b.entry+4,none,none)] (outArg c) := by
  have offEq : off k ⟨1,by cases k <;> decide⟩ = 4 := by cases k <;> rfl
  refine tick (i := 1) (op := ⟨.mov .q (.reg .r9) (.reg .rdx),3⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (original c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · rfl
  · simp [outArg,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.output,c.input,c.state,Buffers.count,Buffers.table,atByte] <;> rfl

theorem run2 : Route c (outArg c) [(c.d.b.entry+7,none,none)] (handleArg c) := by
  have offEq : off k ⟨2,by cases k <;> decide⟩ = 7 := by cases k <;> rfl
  refine tick (i := 2) (op := ⟨.mov .q (.reg .rcx) (.reg .rsi),3⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (original c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · rfl
  · simp [handleArg,outArg,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.output,c.input,c.state,Buffers.count,Buffers.table,atByte] <;> rfl

theorem run3 : Route c (handleArg c) [(c.d.b.entry+10,none,none)] (stateArg c) := by
  have offEq : off k ⟨3,by cases k <;> decide⟩ = 10 := by cases k <;> rfl
  refine tick (i := 3) (op := ⟨.mov .q (.reg .r8) (.reg .rdi),3⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (original c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · rfl
  · simp [stateArg,handleArg,outArg,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.output,c.input,c.state,Buffers.count,Buffers.table,atByte] <;> rfl

theorem run4 : Route c (stateArg c) [(c.d.b.entry+13,none,some (c.d.b.low+8,8))] (spill c) := by
  have offEq : off k ⟨4,by cases k <;> decide⟩ = 13 := by cases k <;> rfl
  refine tick (i := 4) (op := ⟨.mov .q (.mem {base := some .rsp}) (.imm (BitVec.ofNat 64 k.stride)),8⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (original c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) ?_
  · simp [observe,stateArg,handleArg,outArg,start,addr,Ea.addr,Ea.offset,Regs.get]
  · have stride : BitVec.ofNat 64 k.stride = c.d.v.stride := by rw [← c.d.layout.strideValue,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp [spill,stateArg,handleArg,outArg,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.output,c.input,c.state,Buffers.count,Buffers.table,atByte,stride,BitVec.setWidth_eq] <;> rfl
  · intro a w h
    cases h
    exact stackFit c (i := 8) (by decide)

theorem run5 : Route c (spill c) [(c.d.b.entry+21,none,none)] (strideArg c) := by
  have offEq : off k ⟨5,by cases k <;> decide⟩ = 21 := by cases k <;> rfl
  refine tick (i := 5) (op := ⟨.mov .q (.reg .rdx) (.reg .rsp),3⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (spilled c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · rfl
  · simp [strideArg,spill,stateArg,handleArg,outArg,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.output,c.input,c.state,Buffers.count,Buffers.table,atByte] <;> rfl

theorem run6 : Route c (strideArg c) [(c.d.b.entry+24,none,none)] (countArg c) := by
  have offEq : off k ⟨6,by cases k <;> decide⟩ = 24 := by cases k <;> rfl
  refine tick (i := 6) (op := ⟨.lea .q .rsi {base := some .r8, disp := BitVec.ofNat 64 k.countField},7⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (spilled c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · rfl
  · simp [countArg,strideArg,spill,stateArg,handleArg,outArg,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.output,c.input,c.state,Buffers.count,Buffers.table,atByte] <;> rfl

theorem run7 : Route c (countArg c) [(c.d.b.entry+31,none,none)] (tableArg c) := by
  have offEq : off k ⟨7,by cases k <;> decide⟩ = 31 := by cases k <;> rfl
  refine tick (i := 7) (op := ⟨.lea .q .rdi {base := some .r8, disp := BitVec.ofNat 64 k.tableField},7⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (spilled c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  · rfl
  · simp [tableArg,countArg,strideArg,spill,stateArg,handleArg,outArg,start,step,Cpu.stopped,c.live,Op.lockIllegal,wellFormed2,
      Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,
      Cpu.setRip,Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
      Cpu.writeMem,BitVec.add_assoc,c.output,c.input,c.state,Buffers.count,Buffers.table,atByte] <;> rfl

theorem run8 : Route c (tableArg c) [(c.d.b.entry+38,none,some (c.d.b.low,8))] (launch c) := by
  have offEq : off k ⟨8,by cases k <;> decide⟩ = 38 := by cases k <;> rfl
  refine tick (i := 8) (op := ⟨.call (.rel (delta k)),5⟩) (by cases k <;> decide)
    (by rw [offEq];rfl) c.live (spilled c) (by cases k <;> rfl) ?_ ?_
    (fun _ _ h => by cases h) ?_
  · change (_,_,some (c.d.b.low+8-8,8)) = _;rw [BitVec.add_sub_cancel];rfl
  · have a : canonical c.d.b.target = true := c.canon (c.d.b.callee os.profile) (by simp) _
      ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by rw [childWidth];decide)⟩
    have pc : (tableArg c).rip + 5#64 + delta k = c.d.b.target := destination c
    have sp : (tableArg c).regs.rsp - 8#64 = c.d.b.low := BitVec.add_sub_cancel _ _
    have nx : (tableArg c).rip + 5#64 = c.d.b.entry+43 := by
      change c.d.b.entry+38+5 = _;rw [BitVec.add_assoc];rfl
    have live : (tableArg c).ms = none := c.live
    have dest : c.d.b.entry + 43#64 + delta k = c.d.b.target := by have := destination c;bv_omega
    simp [step,Cpu.stopped,live,dest,a,Cpu.push,Cpu.setReg,Cpu.setRip,launch,Value.writeView,
      Value.trunc,Regs.set,Regs.get,Size.mask,Cpu.writeMem,sp,nx,mask] <;> rfl
  · intro a w h
    cases h
    simpa [atByte] using stackFit c (i := 0) (by decide)

theorem setupRun : Route c c.s (setup c.d.b) (launch c) :=
  .cons (run0 c) (.cons (run1 c) (.cons (run2 c) (.cons (run3 c) (.cons (run4 c)
    (.cons (run5 c) (.cons (run6 c) (.cons (run7 c) (run8 c))))))))

end Quic.Lookup.X86_64
