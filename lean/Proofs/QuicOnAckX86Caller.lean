import Expected.QuicOnAckX86Caller
import Std.Tactic.BVDecide

namespace Quic.OnAck.X86_64.Caller

open X86
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private theorem fetchAt (variant : CallerLink) (base : Val) (s : Cpu) (off : Nat) (valid : off < 2^64)
    (location : s.rip = base + BitVec.ofNat 64 off) (loaded : memoryImage base s.mem = image variant)
    (i : Instr) (code : decode ((image variant).drop off) = some i) : fetch base s = some i := by
  unfold fetch
  rw [loaded, location]
  have cancel : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt valid]

private theorem one (base : Val) (s v t : Cpu) (i : Instr) (alive : s.ms = none)
    (decoded : fetch base s = some i) (executed : step i s = v) {events : List Event}
    (rest : Fetched base v events t) : Fetched base s (observe i s :: events) t :=
  Fetched.next alive decoded (executed.symm ▸ rest)

private theorem join {base : Val} {s t u : Cpu} {left right : List Event}
    (l : Fetched base s left t) (r : Fetched base t right u) : Fetched base s (left ++ right) u := by
  induction l with
  | done => exact r
  | next running fetch _ ih => exact .next running fetch (ih r)

private theorem mask64 (x : Val) : x &&& 18446744073709551615#64 = x := by bv_decide


private def stateA (base : Val) (s : Cpu) : Cpu := {s with rip := base + 5, regs := {s.regs with rsi := request s}}

private def stateB (base : Val) (s : Cpu) : Cpu := {(stateA base s) with rip := base + 8, regs := {(stateA base s).regs with rax := s.regs.rbx}}

private def stateC (base : Val) (s : Cpu) : Cpu := {(stateB base s) with
    rip := base + 11
    regs := {(stateB base s).regs with rax := packedOffset s}
    flags := Flags.sub .q s.regs.rbx s.regs.r15 s.flags}

private def stateD (base : Val) (s : Cpu) : Cpu := {(stateC base s) with rip := base + 14, mem := request0 s}

private def stateE (base : Val) (s : Cpu) : Cpu := {(stateD base s) with rip := base + 18, mem := request1 s}

private def stateF (base : Val) (s : Cpu) : Cpu := {(stateE base s) with rip := base + 23, regs := {(stateE base s).regs with rax := packedCount s}}

private def stateG (base : Val) (s : Cpu) : Cpu := {(stateF base s) with rip := base + 27, mem := request2 s}

private def stateH (base : Val) (s : Cpu) : Cpu := {(stateG base s) with rip := base + 31, regs := {(stateG base s).regs with rax := packedDelay s}}

private def stateK (base : Val) (s : Cpu) : Cpu := {(stateH base s) with rip := base + 35, mem := request3 s}

private def stateL (base : Val) (s : Cpu) : Cpu := {(stateK base s) with rip := base + 38, regs := {(stateK base s).regs with rdi := s.regs.r15}}

private def stateM (base : Val) (s : Cpu) : Cpu := {(stateL base s) with rip := base + 42, regs := {(stateL base s).regs with rdx := packedRanges s}}

private def stateT (base target : Val) (s : Cpu) : Cpu := ((stateM base s).push .q (base + 47#64)).setRip target

private def i0  : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩

private def i1  : Instr := ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩

private def i2  : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩

private def i3  : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩

private def i4  : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r13), 4⟩

private def i5  : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩

private def i6  : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩

private def i7  : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 88}), 4⟩

private def i8  : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩

private def i9  : Instr := ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩

private def i10  : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩

private def i11 (variant : CallerLink) : Instr := ⟨.call (.rel (-variant.distance)), 5⟩

private theorem stepA (base : Val) (s : Cpu) (alive : s.ms = none) (pc : s.rip = base) :
    step i0 s = stateA base s := by
  simp [i0, stateA, pc, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepB (base : Val) (s : Cpu) (alive : s.ms = none) :
    step i1 (stateA base s) = stateB base s := by
  simp [i1, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepC (base : Val) (s : Cpu) (alive : s.ms = none) :
    step i2 (stateB base s) = stateC base s := by
  simp [i2, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepD (base : Val) (s : Cpu) (alive : s.ms = none) :
    step i3 (stateC base s) = stateD base s := by
  simp [i3, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepE (base : Val) (s : Cpu) (alive : s.ms = none) :
    step i4 (stateD base s) = stateE base s := by
  simp [i4, stateE, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepF (variant : CallerLink) (base : Val) (s : Cpu) (alive : s.ms = none) (grants : CallerMemory base s variant) :
    step i5 (stateE base s) = stateF base s := by
  simp [i5, stateF, stateE, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request, grants.count,
    grants.delay, grants.ranges]
  simpa [request0, request1, request2, request3, packedOffset, request, BitVec.add_assoc] using grants.count

private theorem stepG (base : Val) (s : Cpu) (alive : s.ms = none) :
    step i6 (stateF base s) = stateG base s := by
  simp [i6, stateG, stateF, stateE, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepH (variant : CallerLink) (base : Val) (s : Cpu) (alive : s.ms = none) (grants : CallerMemory base s variant) :
    step i7 (stateG base s) = stateH base s := by
  simp [i7, stateH, stateG, stateF, stateE, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request, grants.count,
    grants.delay, grants.ranges]
  simpa [request0, request1, request2, request3, packedOffset, request, BitVec.add_assoc] using grants.delay

private theorem stepK (base : Val) (s : Cpu) (alive : s.ms = none) :
    step i8 (stateH base s) = stateK base s := by
  simp [i8, stateK, stateH, stateG, stateF, stateE, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepL (base : Val) (s : Cpu) (alive : s.ms = none) :
    step i9 (stateK base s) = stateL base s := by
  simp [i9, stateL, stateK, stateH, stateG, stateF, stateE, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request]

private theorem stepM (variant : CallerLink) (base : Val) (s : Cpu) (alive : s.ms = none) (grants : CallerMemory base s variant) :
    step i10 (stateL base s) = stateM base s := by
  simp [i10, stateM, stateL, stateK, stateH, stateG, stateF, stateE, stateD, stateC, stateB, stateA, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, Ea.addr, Ea.offset, Flags.subResult, Size.mask, mask64, BitVec.add_assoc,
    request0, request1, request2, request3, packedOffset, request, grants.count,
    grants.delay, grants.ranges]
  simpa [request0, request1, request2, request3, packedOffset, request, BitVec.add_assoc] using grants.ranges

private theorem directCall (s : Cpu) (d : Val) (live : s.ms = none)
    (good : canonical (s.rip + 5#64 + d) = true) :
    step ⟨.call (.rel d), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + d) := by
  change (if s.stopped then s else if canonical (s.rip + 5#64 + d) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, good, if_pos]

private theorem stepT (variant : CallerLink) (base : Val) (s : Cpu) (alive : s.ms = none) (target : Val)
    (linked : base + 47#64 - variant.distance = target) (canonicalTarget : canonical target = true) :
    step (i11 variant) (stateM base s) = stateT base target s := by
  have dest : (stateM base s).rip + 5#64 + (-variant.distance) = target := by
    change base + 42#64 + 5#64 + (-variant.distance) = target
    rw [← linked]
    bv_omega
  have linkAddress : (stateM base s).rip + 5#64 = base + 47#64 := by
    change base + 42#64 + 5#64 = _
    bv_omega
  have taken := directCall (stateM base s) (-variant.distance) alive (by simpa only [dest] using canonicalTarget)
  change step (i11 variant) _ = _ at taken
  rw [taken, dest, linkAddress]
  rfl

theorem fetched_caller_for (variant : CallerLink) : CallerExpectedFor variant := by
  intro base target s alive pc grants linked canonicalTarget
  let a := stateA base s
  let b := stateB base s
  let c := stateC base s
  let d := stateD base s
  let e := stateE base s
  let f := stateF base s
  let g := stateG base s
  let h := stateH base s
  let k := stateK base s
  let l := stateL base s
  let m := stateM base s
  let t := stateT base target s
  have run0 :=
    one base s a a i0 alive (fetchAt variant base s 0 (by decide) (by simpa using pc)
      (grants.code (s.mem) (by simp)) i0 (by cases variant <;> decide)) (stepA base s alive pc) (.done a)
  have run1 :=
    one base a b b i1 alive (fetchAt variant base a 5 (by decide) rfl
      (grants.code (s.mem) (by simp)) i1 (by cases variant <;> decide)) (stepB base s alive) (.done b)
  have run2 :=
    one base b c c i2 alive (fetchAt variant base b 8 (by decide) rfl
      (grants.code (s.mem) (by simp)) i2 (by cases variant <;> decide)) (stepC base s alive) (.done c)
  have run3 :=
    one base c d d i3 alive (fetchAt variant base c 11 (by decide) rfl
      (grants.code (s.mem) (by simp)) i3 (by cases variant <;> decide)) (stepD base s alive) (.done d)
  have run4 :=
    one base d e e i4 alive (fetchAt variant base d 14 (by decide) rfl
      (grants.code (request0 s) (by simp)) i4 (by cases variant <;> decide)) (stepE base s alive) (.done e)
  have run5 :=
    one base e f f i5 alive (fetchAt variant base e 18 (by decide) rfl
      (grants.code (request1 s) (by simp)) i5 (by cases variant <;> decide)) (stepF variant base s alive grants) (.done f)
  have run6 :=
    one base f g g i6 alive (fetchAt variant base f 23 (by decide) rfl
      (grants.code (request1 s) (by simp)) i6 (by cases variant <;> decide)) (stepG base s alive) (.done g)
  have run7 :=
    one base g h h i7 alive (fetchAt variant base g 27 (by decide) rfl
      (grants.code (request2 s) (by simp)) i7 (by cases variant <;> decide)) (stepH variant base s alive grants) (.done h)
  have run8 :=
    one base h k k i8 alive (fetchAt variant base h 31 (by decide) rfl
      (grants.code (request2 s) (by simp)) i8 (by cases variant <;> decide)) (stepK base s alive) (.done k)
  have run9 :=
    one base k l l i9 alive (fetchAt variant base k 35 (by decide) rfl
      (grants.code (request3 s) (by simp)) i9 (by cases variant <;> decide)) (stepL base s alive) (.done l)
  have run10 :=
    one base l m m i10 alive (fetchAt variant base l 38 (by decide) rfl
      (grants.code (request3 s) (by simp)) i10 (by cases variant <;> decide)) (stepM variant base s alive grants) (.done m)
  have run11 :=
    one base m t t (i11 variant) alive (fetchAt variant base m 42 (by decide) rfl
      (grants.code (request3 s) (by simp)) (i11 variant) (by cases variant <;> decide)) (stepT variant base s alive target linked canonicalTarget) (.done t)
  have run := (join run0 (join run1 (join run2 (join run3 (join run4 (join run5 (join run6 (join run7 (join run8 (join run9 (join run10 run11)))))))))))
  exact ⟨t, _, run, alive, rfl, rfl, rfl, rfl⟩

theorem fetched_caller : CallerExpected := fetched_caller_for .initial

theorem fetched_rebound_caller : ReboundCallerExpected := fetched_caller_for .retirementRebound

end Quic.OnAck.X86_64.Caller
