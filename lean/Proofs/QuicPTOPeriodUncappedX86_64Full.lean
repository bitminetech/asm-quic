import Expected.QuicPTOPeriodUncappedX86_64Remaining
import Expected.QuicPTOPeriodUncappedX86_64Variance
import Proofs.QuicPTOPeriodUncappedReference

namespace Quic.PTOPeriodUncapped.X86_64
open X86

set_option maxRecDepth 4096

private theorem allOnes (x : Word) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

private theorem zero (a b : BitVec 64) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

private def move (s : Cpu) (r : GPR) (v pc : Word) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private theorem loadWord (s : Cpu) (d b : GPR) (disp : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      move s d (s.mem.readSize .q (s.regs.get b + (↑disp : Word))) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.writeView]
  try (cases d <;> rfl)

private def compare (s : Cpu) (lhs rhs pc : Word) : Cpu :=
  {s with flags := Flags.sub .q lhs rhs s.flags, rip := pc}

private theorem ret (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private theorem carry (a b : Word) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

private theorem fetchedStep (base : Word) (s u : Cpu) (off : Nat) (i : Instr)
    (image : memoryImage base s.mem = byteImage) (live : s.ms = none)
    (pc : s.rip = address base off) (decoded : decodeFull (byteImage.drop off) = some i)
    (ev : observe i s = event) (exec : step i s = u) (rest : FetchedFull base u trace t) :
    FetchedFull base s (event :: trace) t := by
  have bound : off < 2^64 := by
    by_cases h : off < byteImage.length
    · change off < 108 at h
      omega
    · have empty : byteImage.drop off = [] := List.drop_eq_nil_of_le (by omega)
      rw [empty] at decoded
      cases decoded
  have fetched : fetchFull base s = some i := by
    unfold fetchFull
    rw [image, pc]
    have cancel : address base off - base = BitVec.ofNat 64 off := by
      unfold address
      bv_omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact decoded
  rw [← ev]
  rw [← exec] at rest
  exact .next live fetched rest

private theorem cmpSpace (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ s =
      compare s s.regs.rsi 2 (s.rip + 4#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]
  rfl

private theorem moveStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s =
      move s .rax 2 (s.rip + 5#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView]

private theorem nextPC (base : Word) (m n : Nat) :
    address base m + BitVec.ofNat 64 n = address base (m+n) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

private def varianceShift : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 62), 4⟩

private theorem shiftVariance (s : Cpu) (live : s.ms = none) :
    step varianceShift s =
      let v := s.regs.r8 >>> (62 : Nat)
      let (cfU, s) := s.undefBit
      let (ofU, s) := s.undefBit
      let (afU, s) := s.undefBit
      move (s.setFlags (Flags.shiftFlags .shr .q s.regs.r8 v 62 cfU ofU afU s.flags))
        .r8 v (s.rip + 4#64) := by
  simp [varianceShift, move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Regs.get, Size.mask, Flags.shiftCount, allOnes]

private theorem shiftZF (a : Word) (f : Flags) (cu ou au : Bool) :
    (Flags.shiftFlags .shr .q a (a >>> (62 : Nat)) 62 cu ou au f).zf =
      ((a >>> (62 : Nat)) == 0) := by
  unfold Flags.shiftFlags
  simp [Flags.fromResult, Value.isZero, Value.trunc, Size.mask, allOnes]

private theorem shiftImmediate (s : Cpu) (d : GPR) (k : ShiftKind) (cnt : BitVec 8) (n : Nat)
    (amount : Flags.shiftCount .q cnt = n) (live : s.ms = none) :
    step ⟨.shift k .q (.reg d) (.imm8 cnt), 4⟩ s =
      let a := s.regs.get d
      let v := match k with
        | .shl => a <<< n
        | .shr => a >>> n
        | .sar => Value.sar .q a n
      let new := if n = 0 then s else
        let (cfU, s) := s.undefBit
        let (ofU, s) := s.undefBit
        let (afU, s) := s.undefBit
        s.setFlags (Flags.shiftFlags k .q a v n cfU ofU afU s.flags)
      move new d v (s.rip + 4#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Size.mask, allOnes, amount]
  split <;> cases k <;> simp [live]

private theorem addMem (s : Cpu) (b d : GPR) (disp : Int) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg d) (.mem {base := some b, disp := disp}), 7⟩ s =
      let a := s.regs.get d
      let v := s.mem.readSize .q (s.regs.get b + (↑disp : Word))
      move (s.setFlags (Flags.add .q a v s.flags)) d (a + v) (s.rip + 7#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView, Value.trunc,
    Flags.addResult, Size.mask, allOnes]

private theorem cmpReg (s : Cpu) (a b : GPR) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), 3⟩ s =
      compare s (s.regs.get a) (s.regs.get b) (s.rip + 3#64) := by
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]

private theorem moveReg (s : Cpu) (d a : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg a), 3⟩ s =
      move s d (s.regs.get a) (s.rip + 3#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc,
    Size.mask, allOnes, Value.writeView]

private theorem cmovReg (s : Cpu) (cc : Cc) (d a : GPR) (live : s.ms = none) :
    step ⟨.cmov cc .q d (.reg a), 4⟩ s =
      move s d (if cc.eval s.flags then s.regs.get a else s.regs.get d) (s.rip + 4#64) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.trunc, Size.mask, allOnes, Value.writeView]

private theorem addCarry (a b : Word) (f : Flags) :
    (Flags.add .q a b f).cf = decide ((a + b).toNat < a.toNat) := by
  simp [Flags.add, Flags.addCF, Value.uval, Size.bits, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  omega


private theorem reachGuard (base : Word) (s : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable) (valid : (inputs s).space.toNat ≤ 2) :
    ∃ q, FetchedFull base s (frontTrace base s) q ∧
      q.rip = address base 23 ∧ q.mem = s.mem ∧ q.ms = none ∧
      q.regs.rsi = (inputs s).space ∧ q.regs.rax = (inputs s).variance ∧
      q.regs.rdi = s.regs.rdi ∧ q.regs.rdx = s.regs.rdx ∧ q.regs.rsp = s.regs.rsp ∧
      q.flags.zf = ((inputs s).variance >>> (62 : Nat) == 0) ∧
      nonvolatile q = nonvolatile s ∧ ambient q = ambient s := by
  let space := (inputs s).space
  let variance := (inputs s).variance
  let q3 := move s .rsi space (address base 3)
  let q7 := compare q3 space 2 (address base 7)
  let q9 := {q7 with rip := address base 9}
  let q16 := move q9 .rax variance (address base 16)
  let q19 := move q16 .r8 variance (address base 19)
  let cfU := q19.undefBit.1
  let d1 := q19.undefBit.2
  let ofU := d1.undefBit.1
  let d2 := d1.undefBit.2
  let afU := d2.undefBit.1
  let d3 := d2.undefBit.2
  let shifted := variance >>> (62 : Nat)
  let q23 := move (d3.setFlags (Flags.shiftFlags .shr .q variance shifted 62 cfU ofU afU d3.flags))
    .r8 shifted (address base 23)
  refine ⟨q23, ?_, rfl, rfl, e.live, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · unfold frontTrace
    apply fetchedStep base s q3 0 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ e.image e.live
    · simpa [address] using e.ip
    · decide +kernel
    · simp [observe, Ea.addr, Ea.offset, Regs.get, e.ip, address]
    · have exec := loadWord s .rsi .rsi 0 3 e.live
      change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ s = _ at exec
      rw [exec, e.ip]
      change move s .rsi (s.mem.readSize .q (s.regs.rsi + 0#64)) (base + 3#64) = q3
      rw [BitVec.add_zero]
      rfl
    apply fetchedStep base q3 q7 3 ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ e.image e.live rfl
      (by decide +kernel) rfl
    · rw [cmpSpace q3 e.live]
      change compare q3 space 2 (address base 3 + 4#64) = _
      rw [nextPC base 3 4]
    apply fetchedStep base q7 q9 7 ⟨.jcc .a 93, 2⟩ e.image e.live rfl (by decide +kernel) rfl
    · have branch : Cc.eval .a q7.flags = false := by
        change (! (Flags.sub .q space 2 s.flags).cf && ! (Flags.sub .q space 2 s.flags).zf) = false
        rw [carry, zero]
        by_cases equal : space = 2
        · simp [equal]
        · have lt : space.toNat < (2#64).toNat := by
            have hn : space.toNat ≠ (2#64).toNat := fun c => equal (BitVec.eq_of_toNat_eq c)
            change space.toNat ≤ 2 at valid
            change space.toNat ≠ 2 at hn
            change space.toNat < 2
            omega
          change space.toNat < (OfNat.ofNat 2 : Word).toNat at lt
          rw [decide_eq_true lt]
          rfl
      simp [step, Cpu.stopped, show q7.ms = none from e.live, Op.lockIllegal, branch, Cpu.setRip,
        show q7.rip + 2#64 = address base 9 from nextPC base 7 2, q9]
    apply fetchedStep base q9 q16 9 ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 2280}), 7⟩
      e.image e.live rfl (by decide +kernel)
    · simp [observe, Ea.addr, Ea.offset, Regs.get, varianceOffset, q9, q7, q3, move, compare, Regs.set]
    · have exec := loadWord q9 .rax .rdi 2280 7 e.live
      change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 2280}), 7⟩ q9 = _ at exec
      rw [exec]
      change move q9 .rax variance (address base 9 + 7#64) = _
      rw [nextPC base 9 7]
    apply fetchedStep base q16 q19 16 ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ e.image e.live rfl
      (by decide +kernel) rfl
    · have live : q16.ms = none := e.live
      simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, allOnes, Value.writeView,
        move, show q16.regs.get .rax = variance from rfl,
        show q16.rip + 3#64 = address base 19 from nextPC base 16 3, q19]
    apply fetchedStep base q19 q23 19 varianceShift e.image e.live rfl (by decide +kernel) rfl
    · rw [shiftVariance q19 e.live]
      change move (d3.setFlags (Flags.shiftFlags .shr .q variance shifted 62 cfU ofU afU d3.flags))
        .r8 shifted (address base 19 + 4#64) = _
      rw [nextPC base 19 4]
    exact .done q23
  · exact shiftZF _ _ _ _ _
  · simp [q23, move, Cpu.setFlags, ambient, d3, d2, d1, Cpu.undefBit, q19, q16, q9, q7, q3, compare]
    unfold Flags.shiftFlags
    simp [Flags.fromResult, Flags.sub]

private theorem joinTrace {base : Word} {s q t : Cpu} {left right : List Event}
    (front : FetchedFull base s left q) (tail : FetchedFull base q right t) :
    FetchedFull base s (left ++ right) t := by
  induction front with
  | done => exact tail
  | next run decode _ ih => exact .next run decode (ih tail)

private theorem jumpSkip (s : Cpu) (cc : Cc) (disp : Int) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

private theorem jumpTake (s : Cpu) (cc : Cc) (disp : Int) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 2#64 + (↑disp : Word)) = true) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64 + (↑disp : Word)} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem moveImm32 (s : Cpu) (d : GPR) (v : Int) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg d) (.imm v), n⟩ s =
      move s d (Value.trunc .d (↑v : Word)) (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView]
  rw [BitVec.and_assoc]
  rfl

private theorem reachSmoothGuard (base : Word) (s q : Cpu)
    (im : memoryImage base q.mem = byteImage) (pc : q.rip = address base 23)
    (live : q.ms = none) (sameMemory : q.mem = s.mem)
    (space : q.regs.rsi = (inputs s).space) (v : q.regs.rax = (inputs s).variance)
    (conn : q.regs.rdi = s.regs.rdi) (out : q.regs.rdx = s.regs.rdx) (sp : q.regs.rsp = s.regs.rsp)
    (zf : q.flags.zf = ((inputs s).variance >>> (62 : Nat) == 0))
    (saved : nonvolatile q = nonvolatile s) (amb : ambient q = ambient s)
    (fit : (inputs s).variance >>> (62 : Nat) = 0) :
    ∃ t, FetchedFull base q (smoothTrace base s) t ∧
      t.rip = address base 49 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rsi = (inputs s).space ∧ t.regs.rdi = s.regs.rdi ∧
      t.regs.rdx = s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = basePeriod (inputs s).variance + (inputs s).smooth ∧
      t.flags.cf = decide ((basePeriod (inputs s).variance + (inputs s).smooth).toNat <
        (basePeriod (inputs s).variance).toNat) ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let q25 := {q with rip := address base 25}
  let four := (inputs s).variance <<< (2 : Nat)
  let d1 := q25.undefBit.2
  let d2 := d1.undefBit.2
  let d3 := d2.undefBit.2
  let q29 := move (d3.setFlags (Flags.shiftFlags .shl .q (inputs s).variance four 2
    q25.undefBit.1 d1.undefBit.1 d2.undefBit.1 d3.flags)) .rax four (address base 29)
  let q35 := move q29 .r8 1000 (address base 35)
  let q38 := compare q35 four 1000 (address base 38)
  let spread := basePeriod (inputs s).variance
  let q42 := move q38 .rax spread (address base 42)
  let smoothed := (inputs s).smooth
  let t := move (q42.setFlags (Flags.add .q spread smoothed q42.flags)) .rax (spread + smoothed) (address base 49)
  have frame : t.regs.rsi = q.regs.rsi ∧ t.regs.rdi = q.regs.rdi ∧
      t.regs.rdx = q.regs.rdx ∧ t.regs.rsp = q.regs.rsp ∧ nonvolatile t = nonvolatile q := by
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨t, ?_, rfl, sameMemory, live, frame.1.trans space, frame.2.1.trans conn,
    frame.2.2.1.trans out, frame.2.2.2.1.trans sp, rfl, addCarry _ _ _, frame.2.2.2.2.trans saved, ?_⟩
  · unfold smoothTrace
    apply fetchedStep base q q25 23 ⟨.jcc .ne 77, 2⟩ im live pc (by decide +kernel)
    · simp [observe, pc]
    · have exec := jumpSkip q .ne 77 live (by simp [Cc.eval, zf, fit])
      change step ⟨.jcc .ne 77, 2⟩ q = _ at exec
      rw [exec]
      simp [q25, pc, show address base 23 + 2#64 = address base 25 from nextPC base 23 2]
    apply fetchedStep base q25 q29 25 ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩ im live rfl (by decide +kernel) rfl
    · rw [shiftImmediate q25 .rax .shl 2 2 (by decide) live]
      change move (d3.setFlags (Flags.shiftFlags .shl .q q.regs.rax (q.regs.rax <<< (2 : Nat)) 2
        q25.undefBit.1 d1.undefBit.1 d2.undefBit.1 d3.flags)) .rax (q.regs.rax <<< (2 : Nat))
        (address base 25 + 4#64) = _
      rw [v, nextPC base 25 4]
    apply fetchedStep base q29 q35 29 ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩ im live rfl (by decide +kernel) rfl
    · have exec := moveImm32 q29 .r8 1000 6 live
      change step ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩ q29 = _ at exec
      rw [exec]
      change move q29 .r8 1000 (address base 29 + 6#64) = _
      rw [nextPC base 29 6]
    apply fetchedStep base q35 q38 35 ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ im live rfl (by decide +kernel) rfl
    · rw [cmpReg q35 .rax .r8 live]
      change compare q35 four 1000 (address base 35 + 3#64) = _
      rw [nextPC base 35 3]
    apply fetchedStep base q38 q42 38 ⟨.cmov .b .q .rax (.reg .r8), 4⟩ im live rfl (by decide +kernel) rfl
    · rw [cmovReg q38 .b .rax .r8 live]
      change move q38 .rax (if (Flags.sub .q four 1000 q35.flags).cf then 1000 else four)
        (address base 38 + 4#64) = _
      rw [carry, nextPC base 38 4]
      change move q38 .rax (if decide (four.toNat < granularity) then 1000 else four) _ = _
      by_cases lt : four.toNat < granularity <;> simp [lt, q42, spread, basePeriod, ← show four = (inputs s).variance <<< (2 : Nat) from rfl]
    apply fetchedStep base q42 t 42 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2272}), 7⟩
      im live rfl (by decide +kernel)
    · simp [observe, Ea.addr, Ea.offset, Regs.get, q42, q38, q35, q29, q25,
        move, compare, Regs.set, d3, d2, d1, Cpu.undefBit, Cpu.setFlags, conn, smoothOffset]
    · have exec := addMem q42 .rdi .rax 2272 live
      change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2272}), 7⟩ q42 = _ at exec
      rw [exec]
      change move (q42.setFlags (Flags.add .q spread (q.mem.readSize .q (q.regs.rdi + smoothOffset)) q42.flags))
        .rax (spread + q.mem.readSize .q (q.regs.rdi + smoothOffset)) (address base 42 + 7#64) = _
      rw [sameMemory, conn, nextPC base 42 7]
      rfl
    exact .done t
  · have df : t.flags.df = q.flags.df := by
      change (Flags.add .q spread smoothed (Flags.sub .q four 1000
        (Flags.shiftFlags .shl .q (inputs s).variance four 2 q25.undefBit.1 d1.undefBit.1 d2.undefBit.1 d3.flags))).df = _
      unfold Flags.shiftFlags
      simp [Flags.add, Flags.sub, Flags.fromResult]
      rfl
    exact (show ambient t = ambient q from by unfold ambient; rw [df]; rfl).trans amb

private theorem finishFailure (base : Word) (s q : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable)
    (pc : q.rip = address base 102) (mem : q.mem = s.mem) (live : q.ms = none)
    (sp : q.regs.rsp = s.regs.rsp) (saved : nonvolatile q = nonvolatile s)
    (amb : ambient q = ambient s) (ref : result (inputs s) = (2, none)) :
    ∃ t, FetchedFull base q (failureTail base s) t ∧ t.mem = referenceMemory s ∧ NormalReturn s t := by
  let q114 := move q .rax 2 (address base 107)
  let t := {q114 with
    regs := {q114.regs with rsp := s.regs.rsp + 8}
    rip := s.mem.readSize .q s.regs.rsp}
  have im := mem ▸ e.image
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold failureTail
    apply fetchedStep base q q114 102 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ im live pc (by decide +kernel)
    · simp [observe, pc]
    · rw [moveStatus q live, pc]
      exact congrArg (move q .rax 2) (nextPC base 102 5)
    apply fetchedStep base q114 t 107 ⟨.ret, 1⟩ im live rfl (by decide +kernel)
    · simp [observe, q114, move, Regs.set, sp]
    · have target : canonical (q114.mem.readSize .q q114.regs.rsp) = true := by
        change canonical (q.mem.readSize .q q.regs.rsp) = true
        rw [mem, sp]
        exact e.canonicalReturn
      rw [ret q114 live target]
      change {q114 with
        regs := {q114.regs with rsp := q.regs.rsp + 8}
        rip := q.mem.readSize .q q.regs.rsp} = t
      rw [sp, mem]
    exact .done t
  · simp only [referenceMemory, ref]
    exact mem
  · refine ⟨?_, rfl, rfl, live, saved, amb⟩
    rw [ref]
    rfl

private theorem rejectBranch (base : Word) (s q : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable)
    (off : Nat) (cc : Cc) (disp : Int)
    (decoded : decodeFull (byteImage.drop off) = some ⟨.jcc cc disp, 2⟩)
    (dst : address base off + 2#64 + (↑disp : Word) = address base 102)
    (pc : q.rip = address base off) (mem : q.mem = s.mem) (live : q.ms = none)
    (sp : q.regs.rsp = s.regs.rsp) (saved : nonvolatile q = nonvolatile s)
    (amb : ambient q = ambient s) (ref : result (inputs s) = (2, none))
    (condition : cc.eval q.flags = true) :
    ∃ t, FetchedFull base q ((address base off, none, none) :: failureTail base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t := by
  let q109 := {q with rip := address base 102}
  obtain ⟨t, tail, memory, norm⟩ := finishFailure base s q109 readable writable executable
    e rfl mem live sp saved amb ref
  refine ⟨t, ?_, memory, norm⟩
  have im := mem ▸ e.image
  apply fetchedStep base q q109 off ⟨.jcc cc disp, 2⟩ im live pc decoded
  · simp [observe, pc]
  · have ip := pc.symm ▸ dst
    have addrOK : canonical (address base 102) = true := e.canonicalCode 102 (by decide)
    rw [jumpTake q cc disp live condition (ip.symm ▸ addrOK), ip]
  exact tail

private theorem smoothOverflow (base : Word) (s : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable)
    (valid : (inputs s).space.toNat ≤ 2)
    (fits : (inputs s).variance >>> (62 : Nat) = 0)
    (overflow : (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat) :
    ∃ t, FetchedFull base s (frontTrace base s ++ smoothTrace base s ++
      ((address base 49, none, none) :: failureTail base s)) t ∧ t.mem = referenceMemory s ∧ NormalReturn s t := by
  obtain ⟨q, front, pc, mem, live, space, variance, conn, out, sp, zf, saved, amb⟩ :=
    reachGuard base s readable writable executable e valid
  obtain ⟨u, middle, pc', mem', live', space', conn', out', sp', sum, cf, saved', amb'⟩ :=
    reachSmoothGuard base s q (mem ▸ e.image) pc live mem space variance conn out sp zf saved amb fits
  have outcome : result (inputs s) = (2, none) := by
    rw [← checkedPeriod_eq]
    change (if 2 < (inputs s).space.toNat ∨ (inputs s).variance >>> (62 : Nat) ≠ 0 then (2, none)
      else if (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat ∨ _ then (2, none) else _) = _
    rw [if_neg (not_or.mpr ⟨by omega, Classical.not_not.mpr fits⟩), if_pos (Or.inl overflow)]
  have test : Cc.eval .b u.flags = true := by
    change u.flags.cf = true
    rw [cf]
    exact decide_eq_true overflow
  have dst : address base 49 + 2#64 + (↑(51 : Int) : Word) = address base 102 := by
    change address base 49 + 2#64 + 51#64 = _
    rw [nextPC base 49 2, nextPC base 51 51]
  obtain ⟨t, tail, memory, norm⟩ := rejectBranch base s u readable writable executable e 49 .b 51
    (by decide +kernel) dst pc' mem' live' sp' saved' amb' outcome test
  exact ⟨t, joinTrace (joinTrace front middle) tail, memory, norm⟩

private theorem reachDelayChoice (base : Word) (s q : Cpu)
    (im : memoryImage base q.mem = byteImage) (pc : q.rip = address base 49) (live : q.ms = none)
    (space : q.regs.rsi = (inputs s).space) (cf : q.flags.cf = false) :
    ∃ t, FetchedFull base q ([(address base 49, none, none), (address base 51, none, none)] : List Event) t ∧
      t.rip = address base 55 ∧ t.mem = q.mem ∧ t.ms = none ∧ t.regs = q.regs ∧
      t.flags.zf = ((inputs s).space == 2) ∧ nonvolatile t = nonvolatile q ∧ ambient t = ambient q := by
  let q51 := {q with rip := address base 51}
  let t := compare q51 (inputs s).space 2 (address base 55)
  refine ⟨t, ?_, rfl, rfl, live, rfl, zero _ _ _, rfl, ?_⟩
  · apply fetchedStep base q q51 49 ⟨.jcc .b 51, 2⟩ im live pc (by decide +kernel)
    · simp [observe, pc]
    · have exec := jumpSkip q .b 51 live cf
      change step ⟨.jcc .b 51, 2⟩ q = _ at exec
      rw [exec, pc]
      simp [q51, show address base 49 + 2#64 = address base 51 from nextPC base 49 2]
    apply fetchedStep base q51 t 51 ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩ im live rfl (by decide +kernel) rfl
    · rw [cmpSpace q51 live]
      change compare q51 q.regs.rsi 2 (address base 51 + 4#64) = _
      rw [space, nextPC base 51 4]
    exact .done t
  · simp [t, q51, compare, ambient, Flags.sub, Flags.fromResult]

private theorem reachDelayGuard (base : Word) (s q : Cpu)
    (im : memoryImage base q.mem = byteImage) (pc : q.rip = address base 55) (live : q.ms = none)
    (mem : q.mem = s.mem) (conn : q.regs.rdi = s.regs.rdi)
    (zf : q.flags.zf = ((inputs s).space == 2)) (app : (inputs s).space = 2)
    (sum : q.regs.rax = smoothSum s) :
    ∃ t, FetchedFull base q ((address base 55, none, none) :: delayedRoute base s) t ∧
      t.rip = address base 64 ∧ t.mem = q.mem ∧ t.ms = none ∧
      t.regs.rdi = q.regs.rdi ∧ t.regs.rdx = q.regs.rdx ∧ t.regs.rsp = q.regs.rsp ∧
      t.regs.rax = delayedSum s ∧
      t.flags.cf = decide ((delayedSum s).toNat < (smoothSum s).toNat) ∧
      nonvolatile t = nonvolatile q ∧ ambient t = ambient q := by
  let q57 := {q with rip := address base 57}
  let delay := (inputs s).delay
  let t := move (q57.setFlags (Flags.add .q (smoothSum s) delay q57.flags)) .rax
    (smoothSum s + delay) (address base 64)
  have total : delayedSum s = smoothSum s + delay := by unfold delayedSum; rw [if_pos app]
  refine ⟨t, ?_, rfl, rfl, live, rfl, rfl, rfl, total.symm, ?_, rfl, ?_⟩
  · apply fetchedStep base q q57 55 ⟨.jcc .ne 9, 2⟩ im live pc (by decide +kernel)
    · simp [observe, pc]
    · have exec := jumpSkip q .ne 9 live (by simp [Cc.eval, zf, app])
      change step ⟨.jcc .ne 9, 2⟩ q = _ at exec
      rw [exec, pc]
      simp [q57, show address base 55 + 2#64 = address base 57 from nextPC base 55 2]
    apply fetchedStep base q57 t 57 ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2096}), 7⟩
      im live rfl (by decide +kernel)
    · simp [observe, Ea.addr, Ea.offset, Regs.get, q57, conn, delayOffset]
    · have exec := addMem q57 .rdi .rax 2096 live
      change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2096}), 7⟩ q57 = _ at exec
      rw [exec]
      change move (q57.setFlags (Flags.add .q q.regs.rax (q.mem.readSize .q (q.regs.rdi + delayOffset)) q57.flags))
        .rax (q.regs.rax + q.mem.readSize .q (q.regs.rdi + delayOffset)) (address base 57 + 7#64) = _
      rw [mem, conn, sum, nextPC base 57 7]
      rfl
    exact .done t
  · rw [total]
    exact addCarry _ _ _
  · simp [t, q57, move, ambient, Cpu.setFlags, Flags.add, Flags.fromResult]

private theorem joinToDelay (base : Word) (s : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable)
    (valid : (inputs s).space.toNat ≤ 2) (varFits : (inputs s).variance >>> (62 : Nat) = 0)
    (smoothFits : ¬ (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat) :
    ∃ t, FetchedFull base s ((frontTrace base s ++ smoothTrace base s) ++
      [(address base 49, none, none), (address base 51, none, none)]) t ∧
      t.rip = address base 55 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rdx = s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = smoothSum s ∧ t.flags.zf = ((inputs s).space == 2) ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  obtain ⟨q, front, pc, mem, live, space, var, conn, out, sp, zf, saved, amb⟩ :=
    reachGuard base s readable writable executable e valid
  obtain ⟨u, middle, uPC, uMem, uLive, uSpace, uConn, uOut, uSp, uSum, cf, uSaved, uAmbient⟩ :=
    reachSmoothGuard base s q (mem ▸ e.image) pc live mem space var conn out sp zf saved amb varFits
  have cfClear : u.flags.cf = false := cf.trans (decide_eq_false smoothFits)
  obtain ⟨t, tail, tPC, tMem, tLive, regs, tZF, tSaved, tAmbient⟩ :=
    reachDelayChoice base s u (uMem ▸ e.image) uPC uLive uSpace cfClear
  exact ⟨t, joinTrace (joinTrace front middle) tail, tPC, tMem.trans uMem, tLive, regs ▸ uConn,
    regs ▸ uOut, regs ▸ uSp, regs ▸ uSum, tZF, tSaved.trans uSaved, tAmbient.trans uAmbient⟩

private theorem reachBackoff (base : Word) (s : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable)
    (valid : (inputs s).space.toNat ≤ 2) (varFits : (inputs s).variance >>> (62 : Nat) = 0)
    (smoothFits : ¬ (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat)
    (delayFits : ¬ (delayedSum s).toNat < (smoothSum s).toNat) :
    ∃ t, FetchedFull base s (frontTrace base s ++ smoothTrace base s ++ delayTrace base s) t ∧
      t.rip = address base 66 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rdx = s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = delayedSum s ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  obtain ⟨q, start, pc, mem, live, conn, out, sp, sum, zf, saved, amb⟩ :=
    joinToDelay base s readable writable executable e valid varFits smoothFits
  by_cases app : (inputs s).space = 2
  · obtain ⟨u, middle, pc', mem', live', conn', out', sp', sum', cf, saved', amb'⟩ :=
      reachDelayGuard base s q (mem ▸ e.image) pc live mem conn zf app sum
    let t := {u with rip := address base 66}
    have tail : FetchedFull base u [(address base 64, none, none)] t := by
      apply fetchedStep base u t 64 ⟨.jcc .b 36, 2⟩ ((mem'.trans mem) ▸ e.image) live' pc' (by decide +kernel)
      · simp [observe, pc']
      · have exec := jumpSkip u .b 36 live' (cf.trans (decide_eq_false delayFits))
        change step ⟨.jcc .b 36, 2⟩ u = _ at exec
        rw [exec, pc']
        simp [t, show address base 64 + 2#64 = address base 66 from nextPC base 64 2]
      exact .done t
    refine ⟨t, ?_, rfl, mem'.trans mem, live', conn'.trans conn, out'.trans out,
      sp'.trans sp, sum', saved'.trans saved, amb'.trans amb⟩
    simpa [delayTrace, delayPrefix, app, List.append_assoc] using joinTrace start (joinTrace middle tail)
  · let t := {q with rip := address base 66}
    have tail : FetchedFull base q [(address base 55, none, none)] t := by
      apply fetchedStep base q t 55 ⟨.jcc .ne 9, 2⟩ (mem ▸ e.image) live pc (by decide +kernel)
      · simp [observe, pc]
      · have dst : q.rip + 2#64 + (↑(9 : Int) : Word) = address base 66 := by
          rw [pc]
          change address base 55 + 2#64 + 9#64 = _
          rw [nextPC base 55 2, nextPC base 57 9]
        have exec := jumpTake q .ne 9 live (by simp [Cc.eval, zf, show (inputs s).space ≠ 2#64 from app])
          (dst.symm ▸ e.canonicalCode 66 (by decide))
        change step ⟨.jcc .ne 9, 2⟩ q = _ at exec
        rw [exec, dst]
      exact .done t
    refine ⟨t, ?_, rfl, mem, live, conn, out, sp, ?_, saved, amb⟩
    · simpa [delayTrace, delayPrefix, app, show (inputs s).space ≠ 2#64 from app, List.append_assoc] using joinTrace start tail
    · have sum' : delayedSum s = smoothSum s := by
        unfold delayedSum
        rw [if_neg app]
        change smoothSum s + 0#64 = _
        rw [BitVec.add_zero]
      exact sum.trans sum'.symm

private theorem delayOverflow (base : Word) (s : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable)
    (valid : (inputs s).space.toNat ≤ 2) (varFits : (inputs s).variance >>> (62 : Nat) = 0)
    (smoothFits : ¬ (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat)
    (overflow : (delayedSum s).toNat < (smoothSum s).toNat) :
    ∃ t, FetchedFull base s (frontTrace base s ++ smoothTrace base s ++ delayPrefix base ++
      delayedRoute base s ++ (address base 64, none, none) :: failureTail base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t := by
  have app : (inputs s).space = 2 := by
    apply Classical.byContradiction
    intro notApp
    unfold delayedSum at overflow
    rw [if_neg notApp] at overflow
    change (smoothSum s + 0#64).toNat < (smoothSum s).toNat at overflow
    rw [BitVec.add_zero] at overflow
    omega
  obtain ⟨q, start, pc, mem, live, conn, out, sp, sum, zf, saved, amb⟩ :=
    joinToDelay base s readable writable executable e valid varFits smoothFits
  obtain ⟨u, middle, pc', mem', live', conn', out', sp', sum', cf, saved', amb'⟩ :=
    reachDelayGuard base s q (mem ▸ e.image) pc live mem conn zf app sum
  have outcome : result (inputs s) = (2, none) := by
    rw [← checkedPeriod_eq]
    change (if 2 < (inputs s).space.toNat ∨ (inputs s).variance >>> (62 : Nat) ≠ 0 then (2, none)
      else if (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat ∨
        (delayedSum s).toNat < (smoothSum s).toNat ∨ _ then (2, none) else _) = _
    rw [if_neg (not_or.mpr ⟨by omega, Classical.not_not.mpr varFits⟩), if_pos (Or.inr (Or.inl overflow))]
  have dst : address base 64 + 2#64 + (↑(36 : Int) : Word) = address base 102 := by
    change address base 64 + 2#64 + 36#64 = _
    rw [nextPC base 64 2, nextPC base 66 36]
  obtain ⟨t, tail, memory, norm⟩ := rejectBranch base s u readable writable executable e 64 .b 36
    (by decide +kernel) dst pc' (mem'.trans mem) live' (sp'.trans sp) (saved'.trans saved)
    (amb'.trans amb) outcome (cf.trans (decide_eq_true overflow))
  refine ⟨t, ?_, memory, norm⟩
  simpa [delayPrefix, List.append_assoc] using joinTrace start (joinTrace middle tail)

private def shiftedState (s : Cpu) (k : ShiftKind) (r : GPR) (a v : Word) (n : Nat) (pc : Word) : Cpu :=
  let d1 := s.undefBit.2
  let d2 := d1.undefBit.2
  let d3 := d2.undefBit.2
  let new := if n = 0 then s else d3.setFlags (Flags.shiftFlags k .q a v n
    s.undefBit.1 d1.undefBit.1 d2.undefBit.1 d3.flags)
  move new r v pc

private theorem shiftCL (s : Cpu) (d : GPR) (k : ShiftKind) (n : Nat)
    (amount : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = n) (live : s.ms = none) :
    step ⟨.shift k .q (.reg d) .cl, 3⟩ s =
      let a := s.regs.get d
      let v := match k with
        | .shl => a <<< n
        | .shr => a >>> n
        | .sar => Value.sar .q a n
      shiftedState s k d a v n (s.rip + 3#64) := by
  have amount' : Flags.shiftCount .q ((s.regs.get .rcx).setWidth 8 &&& 255#8) = n := by
    simpa [Cpu.getReg, Value.trunc, Size.mask] using amount
  simp [shiftedState, move, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Size.mask, allOnes, amount']
  split <;> cases k <;> simp [live]

private theorem clCount (s : Cpu) (n : Nat) (nLt : n < 64)
    (atCount : s.regs.rcx = BitVec.ofNat 64 n) :
    Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = n := by
  simp [Flags.shiftCount, Cpu.getReg, Value.trunc, Size.mask, Regs.get, atCount,
    BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem above (a b : Word) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (! (Flags.sub .q a b f).cf && ! (Flags.sub .q a b f).zf) = _
  rw [carry, zero]
  by_cases lt : a.toNat < b.toNat
  · rw [decide_eq_true lt, decide_eq_false (by omega : ¬ b.toNat < a.toNat)]
    rfl
  · by_cases eq : a = b
    · simp [eq]
    · have ne : a.toNat ≠ b.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
      rw [decide_eq_false lt, beq_eq_false_iff_ne.mpr eq, decide_eq_true (by omega : b.toNat < a.toNat)]
      rfl

private theorem reachCountGuard (base : Word) (s q : Cpu)
    (im : memoryImage base q.mem = byteImage) (pc : q.rip = address base 66)
    (live : q.ms = none) (mem : q.mem = s.mem) (conn : q.regs.rdi = s.regs.rdi) :
    let t := compare (move q .rcx (inputs s).count (address base 73))
      (inputs s).count 64 (address base 77)
    FetchedFull base q (countTrace base s) t ∧ Cc.eval .ae t.flags = decide (64 ≤ backoff (inputs s).count) := by
  let count := (inputs s).count
  let q73 := move q .rcx count (address base 73)
  let t := compare q73 count 64 (address base 77)
  refine ⟨?_, ?_⟩
  · unfold countTrace
    apply fetchedStep base q q73 66 ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 2296}), 7⟩
      im live pc (by decide +kernel)
    · simp [observe, Ea.addr, Ea.offset, Regs.get, countOffset, pc, conn]
    · have exec := loadWord q .rcx .rdi 2296 7 live
      change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 2296}), 7⟩ q = _ at exec
      rw [exec, pc, mem]
      change move q .rcx (s.mem.readSize .q (q.regs.rdi + countOffset)) (address base 66 + 7#64) = _
      rw [conn, nextPC base 66 7]
      rfl
    apply fetchedStep base q73 t 73 ⟨.bin .cmp .q (.reg .rcx) (.imm 64), 4⟩ im live rfl (by decide +kernel) rfl
    · have exec : step ⟨.bin .cmp .q (.reg .rcx) (.imm 64), 4⟩ q73 =
          compare q73 q73.regs.rcx 64 (q73.rip + 4#64) := by
        have live73 : q73.ms = none := live
        simp [compare, step, Cpu.stopped, live73, Op.lockIllegal, wellFormed2, Operand.isMem,
          Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes, Regs.get]
      rw [exec]
      change compare q73 count 64 (address base 73 + 4#64) = _
      rw [nextPC base 73 4]
    exact .done t
  · change (!(Flags.sub .q count 64 q73.flags).cf) = _
    rw [carry]
    change (!decide (count.toNat < 64)) = decide (64 ≤ count.toNat)
    by_cases h : count.toNat < 64 <;> simp [h, show (64 ≤ count.toNat) = ¬ count.toNat < 64 from propext (by omega)]

private theorem reachLastGuard (base : Word) (s q : Cpu)
    (im : memoryImage base q.mem = byteImage) (pc : q.rip = address base 77) (live : q.ms = none)
    (mem : q.mem = s.mem) (out : q.regs.rdx = s.regs.rdx)
    (sp : q.regs.rsp = s.regs.rsp) (sum : q.regs.rax = delayedSum s)
    (saved : nonvolatile q = nonvolatile s) (amb : ambient q = ambient s)
    (countReg : q.regs.rcx = (inputs s).count)
    (countFits : backoff (inputs s).count < 64)
    (guard : Cc.eval .ae q.flags = false) :
    ∃ t, FetchedFull base q (backoffTrace base) t ∧
      t.rip = address base 94 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rdx = s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rax = outputPeriod s ∧
      t.flags.zf = ((outputPeriod s >>> backoff (inputs s).count) == delayedSum s) ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let count := (inputs s).count
  let n := backoff count
  let total := delayedSum s
  let resultWord := outputPeriod s
  let roundtrip := resultWord >>> n
  have atCount : q.regs.rcx = BitVec.ofNat 64 n := by
    change q.regs.rcx = BitVec.ofNat 64 count.toNat
    rw [BitVec.ofNat_toNat]
    exact countReg
  let q86 := {q with rip := address base 79}
  let q89 := move q86 .r8 total (address base 82)
  let q92 := shiftedState q89 .shl .rax total resultWord n (address base 85)
  let q95 := move q92 .r9 resultWord (address base 88)
  let q98 := shiftedState q95 .shr .r9 resultWord roundtrip n (address base 91)
  let t := compare q98 roundtrip total (address base 94)
  have preserved : t.mem = q.mem ∧ t.ms = q.ms ∧ t.regs.rdx = q.regs.rdx ∧
      t.regs.rsp = q.regs.rsp ∧ t.regs.rax = resultWord ∧ nonvolatile t = nonvolatile q ∧ ambient t = ambient q := by
    by_cases zeroCount : n = 0
    · simp [t, q98, q95, q92, q89, q86, shiftedState, zeroCount, move, compare, Regs.set,
        nonvolatile, ambient, Flags.sub, Flags.fromResult]
    · unfold t q98 q95 q92 q89 q86 shiftedState move compare Regs.set nonvolatile ambient
      simp only [if_neg zeroCount, Cpu.undefBit, Cpu.setFlags]
      unfold Flags.shiftFlags
      simp [Flags.sub, Flags.fromResult]
  obtain ⟨tMem, tLive, tOut, tSp, tResult, tSaved, tAmb⟩ := preserved
  refine ⟨t, ?_, rfl, tMem.trans mem, tLive.trans live, tOut.trans out, tSp.trans sp, tResult, zero _ _ _,
    tSaved.trans saved, tAmb.trans amb⟩
  have h92 : q92.mem = q.mem ∧ q92.ms = none ∧ q92.regs.rcx = BitVec.ofNat 64 n := by
    by_cases z : n = 0 <;> simp [q92, q89, q86, shiftedState, z, move,
      Regs.set, Cpu.undefBit, Cpu.setFlags, live, atCount]
  have h98 : q98.mem = q.mem ∧ q98.ms = none ∧ q98.regs.r8 = total := by
    by_cases z : n = 0 <;> simp [q98, q95, q92, q89, q86, shiftedState, z, move,
      Regs.set, Cpu.undefBit, Cpu.setFlags, live, atCount]

  unfold backoffTrace
  apply fetchedStep base q q86 77 ⟨.jcc .ae 23, 2⟩ im live pc (by decide +kernel)
  · simp [observe, pc]
  · have exec := jumpSkip q .ae 23 live guard
    change step ⟨.jcc .ae 23, 2⟩ q = _ at exec
    rw [exec, pc]
    change {q with rip := address base 77 + 2#64} = _
    rw [nextPC base 77 2]
  apply fetchedStep base q86 q89 79 ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ im live rfl (by decide +kernel) rfl
  · rw [moveReg q86 .r8 .rax live]
    change move q86 .r8 q.regs.rax (address base 79 + 3#64) = _
    rw [sum, nextPC base 79 3]
  apply fetchedStep base q89 q92 82 ⟨.shift .shl .q (.reg .rax) .cl, 3⟩ im live rfl (by decide +kernel) rfl
  · rw [shiftCL q89 .rax .shl n (clCount q89 n countFits atCount) live]
    change shiftedState q89 .shl .rax q.regs.rax (q.regs.rax <<< n) n (address base 82 + 3#64) = _
    rw [sum, nextPC base 82 3]
    rfl
  have at92 : q92.rip = address base 85 := rfl
  apply fetchedStep base q92 q95 85 ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ (h92.1 ▸ im) h92.2.1 at92 (by decide +kernel) rfl
  · rw [moveReg q92 .r9 .rax h92.2.1]
    have acc : q92.regs.get .rax = resultWord := by
      by_cases z : n = 0 <;> simp [q92, shiftedState, z, move, Regs.get, Regs.set]
    rw [acc, at92, nextPC base 85 3]
  apply fetchedStep base q95 q98 88 ⟨.shift .shr .q (.reg .r9) .cl, 3⟩ (h92.1 ▸ im) h92.2.1 rfl (by decide +kernel) rfl
  · rw [shiftCL q95 .r9 .shr n (clCount q95 n countFits h92.2.2) h92.2.1]
    change shiftedState q95 .shr .r9 resultWord roundtrip n (address base 88 + 3#64) = _
    rw [nextPC base 88 3]
  have at98 : q98.rip = address base 91 := rfl
  apply fetchedStep base q98 t 91 ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩ (h98.1 ▸ im) h98.2.1 at98 (by decide +kernel) rfl
  · rw [cmpReg q98 .r9 .r8 h98.2.1]
    have acc : q98.regs.get .r9 = roundtrip := by
      by_cases z : n = 0 <;> simp [q98, shiftedState, z, move, Regs.get, Regs.set]
    change compare q98 (q98.regs.get .r9) q98.regs.r8 (q98.rip + 3#64) = _
    rw [acc, h98.2.2, at98, nextPC base 91 3]
  exact .done t

-- Byte frame lemma from the pinned X86.Effects source.
private theorem writeN_frame (m : Mem) (a b v : BitVec 64) :
    ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) → (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

private theorem writeWord (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ s =
      {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax, rip := s.rip + 3#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, allOnes]

private theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s =
      move (s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)) .rax 0 (s.rip + 2#64) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, move,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Size.mask]

private theorem finishSuccess (base : Word) (s q : Cpu) (readable writable executable : Word → Prop)
    (e : Entry base s readable writable executable)
    (pc : q.rip = address base 94) (mem : q.mem = s.mem) (live : q.ms = none)
    (out : q.regs.rdx = s.regs.rdx) (sp : q.regs.rsp = s.regs.rsp)
    (value : q.regs.rax = outputPeriod s) (zf : q.flags.zf = true)
    (saved : nonvolatile q = nonvolatile s) (amb : ambient q = ambient s)
    (ref : result (inputs s) = (0, some (outputPeriod s))) :
    ∃ t, FetchedFull base q (successTail base s) t ∧ t.mem = referenceMemory s ∧ NormalReturn s t := by
  let q103 := {q with rip := address base 96}
  let updated := s.mem.writeSize .q s.regs.rdx (outputPeriod s)
  let q106 := {q103 with mem := updated, rip := address base 99}
  let q108 := move (q106.undefBit.2.setFlags (Flags.logic .d 0 q106.undefBit.1 q106.flags)) .rax 0
    (address base 101)
  let t := {q108 with
    regs := {q108.regs with rsp := s.regs.rsp + 8},
    rip := s.mem.readSize .q s.regs.rsp}
  have outside (a : Word) (disjoint : ∀ i, i < 8 → a ≠ address s.regs.rdx i) :
      updated.read a = s.mem.read a := by
    exact writeN_frame _ _ _ _ 8 (fun i hi eq => disjoint i hi eq.symm)
  have image : memoryImage base updated = byteImage := by
    rw [← e.image]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (outside (address base i) (fun k hk => e.codeOutput i (List.mem_range.mp hi) k hk))
  have stack : updated.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    apply Mem.readN_congr
    intro i hi
    exact outside (address s.regs.rsp i) (fun k hk => e.stackOutput i hi k hk)
  refine ⟨t, ?_, ?_, ?_⟩
  · unfold successTail
    have im := mem ▸ e.image
    apply fetchedStep base q q103 94 ⟨.jcc .ne 6, 2⟩ im live pc (by decide +kernel)
    · simp [observe, pc]
    · have exec := jumpSkip q .ne 6 live (by simp [Cc.eval, zf])
      change step ⟨.jcc .ne 6, 2⟩ q = _ at exec
      rw [exec, pc]
      simp [q103, show address base 94 + 2#64 = address base 96 from nextPC base 94 2]
    apply fetchedStep base q103 q106 96 ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ im live rfl (by decide +kernel)
    · simp [observe, Ea.addr, Ea.offset, Regs.get, q103, out]
    · rw [writeWord q103 live]
      change {q103 with mem := q.mem.writeSize .q q.regs.rdx q.regs.rax, rip := address base 96 + 3#64} = q106
      rw [out, mem, value, nextPC base 96 3]
    apply fetchedStep base q106 q108 99 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ image live rfl (by decide +kernel) rfl
    · rw [clearStatus q106 live]
      change move (q106.undefBit.2.setFlags (Flags.logic .d 0 q106.undefBit.1 q106.flags)) .rax 0
        (address base 99 + 2#64) = _
      rw [nextPC base 99 2]
    apply fetchedStep base q108 t 101 ⟨.ret, 1⟩ image live rfl (by decide +kernel)
    · simp [observe, q108, q106, q103, move, Regs.set, Cpu.undefBit, Cpu.setFlags, sp]
    · have target : canonical (q108.mem.readSize .q q108.regs.rsp) = true := by
        change canonical (updated.readSize .q q.regs.rsp) = true
        rw [sp, stack]
        exact e.canonicalReturn
      rw [ret q108 live target]
      change {q108 with
    regs := {q108.regs with rsp := q.regs.rsp + 8},
        rip := updated.readSize .q q.regs.rsp} = t
      rw [sp, stack]
    exact .done t
  · simp only [referenceMemory, ref]
    rfl
  · refine ⟨?_, rfl, rfl, live, saved, ?_⟩
    · rw [ref]
      rfl
    · exact (show ambient t = ambient q by
        simp [t, q108, q106, q103, move, Cpu.setFlags, Cpu.undefBit, ambient, Flags.logic, Flags.fromResult]).trans amb

private theorem referenceEquation (s : Cpu) :
    result (inputs s) =
      if 2 < (inputs s).space.toNat ∨ (inputs s).variance >>> (62 : Nat) ≠ 0 then (2, none)
      else if (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat ∨
        (delayedSum s).toNat < (smoothSum s).toNat ∨
        64 ≤ backoff (inputs s).count ∨ outputPeriod s >>> backoff (inputs s).count ≠ delayedSum s then (2, none)
      else (0, some (outputPeriod s)) := checkedPeriod_eq _ |>.symm

private theorem remainingBound (base : Word) (s : Cpu) : (remainingTrace base s).length ≤ 30 := by
  unfold remainingTrace
  split
  · simp [frontTrace, smoothTrace, failureTail]
  split
  · simp [frontTrace, smoothTrace, delayPrefix, delayedRoute, failureTail]
  split <;> unfold delayTrace <;> split <;>
    simp [frontTrace, smoothTrace, delayPrefix, delayedRoute, countTrace, backoffTrace, failureTail, successTail] <;> split <;> simp

theorem remaining_equal : ExpectedRemaining := by
  intro base s readable writable executable e _ valid varFits
  have firstGuard : ¬ (2 < (inputs s).space.toNat ∨ (inputs s).variance >>> (62 : Nat) ≠ 0) :=
    not_or.mpr ⟨by omega, Classical.not_not.mpr varFits⟩
  have bound := remainingBound base s
  by_cases smoothFail : (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat
  · obtain ⟨t, trace, mem, norm⟩ := smoothOverflow base s readable writable executable e valid varFits smoothFail
    exact ⟨t, by simpa only [remainingTrace, if_pos smoothFail] using trace, mem, norm, bound⟩
  · by_cases delayFail : (delayedSum s).toNat < (smoothSum s).toNat
    · obtain ⟨t, trace, mem, norm⟩ := delayOverflow base s readable writable executable e valid varFits smoothFail delayFail
      exact ⟨t, by simpa only [remainingTrace, if_neg smoothFail, if_pos delayFail, List.append_assoc] using trace,
        mem, norm, bound⟩
    · obtain ⟨q, start, pc, mem, live, conn, out, sp, sum, saved, amb⟩ :=
        reachBackoff base s readable writable executable e valid varFits smoothFail delayFail
      let g := compare (move q .rcx (inputs s).count (address base 73))
        (inputs s).count 64 (address base 77)
      have ⟨countRun, guard⟩ := reachCountGuard base s q (mem ▸ e.image) pc live mem conn
      by_cases countFail : 64 ≤ backoff (inputs s).count
      · have outcome : result (inputs s) = (2, none) := by
          rw [referenceEquation, if_neg firstGuard, if_pos (Or.inr (Or.inr (Or.inl countFail)))]
        have dst : address base 77 + 2#64 + (↑(23 : Int) : Word) = address base 102 := by
          change address base 77 + 2#64 + 23#64 = _
          rw [nextPC base 77 2, nextPC base 79 23]
        obtain ⟨t, tail, tMem, norm⟩ := rejectBranch base s g readable writable executable e 77 .ae 23
          (by decide +kernel) dst rfl mem live sp saved amb outcome (guard.trans (decide_eq_true countFail))
        refine ⟨t, ?_, tMem, norm, bound⟩
        simpa only [remainingTrace, if_neg smoothFail, if_neg delayFail, if_pos countFail, List.append_assoc] using
          joinTrace start (joinTrace countRun tail)
      · obtain ⟨u, middle, uPC, uMem, uLive, uOut, uSp, value, zf, uSaved, uAmb⟩ :=
          reachLastGuard base s g (mem ▸ e.image) rfl live mem out sp sum saved amb rfl (Nat.lt_of_not_ge countFail)
              (guard.trans (decide_eq_false countFail))
        by_cases shiftFail : outputPeriod s >>> backoff (inputs s).count ≠ delayedSum s
        · have outcome : result (inputs s) = (2, none) := by
            rw [referenceEquation, if_neg firstGuard, if_pos (Or.inr (Or.inr (Or.inr shiftFail)))]
          have condition : Cc.eval .ne u.flags = true := by
            rw [show Cc.eval .ne u.flags = !u.flags.zf from rfl, zf, beq_eq_false_iff_ne.mpr shiftFail]
            rfl
          have dst : address base 94 + 2#64 + (↑(6 : Int) : Word) = address base 102 := by
            change address base 94 + 2#64 + 6#64 = _
            rw [nextPC base 94 2, nextPC base 96 6]
          obtain ⟨t, tail, tMem, norm⟩ := rejectBranch base s u readable writable executable e 94 .ne 6
            (by decide +kernel) dst uPC uMem uLive uSp uSaved uAmb outcome condition
          refine ⟨t, ?_, tMem, norm, bound⟩
          simpa only [remainingTrace, if_neg smoothFail, if_neg delayFail, if_neg countFail, if_pos shiftFail, List.append_assoc] using
            joinTrace start (joinTrace countRun (joinTrace middle tail))
        · have outcome : result (inputs s) = (0, some (outputPeriod s)) := by
            rw [referenceEquation, if_neg firstGuard, if_neg (not_or.mpr ⟨smoothFail, not_or.mpr ⟨delayFail, not_or.mpr ⟨countFail, shiftFail⟩⟩⟩)]
          have zfSet : u.flags.zf = true := zf.trans (beq_iff_eq.mpr (Classical.not_not.mp shiftFail))
          obtain ⟨t, tail, tMem, norm⟩ := finishSuccess base s u readable writable executable e uPC uMem uLive
            uOut uSp value zfSet uSaved uAmb outcome
          refine ⟨t, ?_, tMem, norm, bound⟩
          simpa only [remainingTrace, if_neg smoothFail, if_neg delayFail, if_neg countFail, if_neg shiftFail, List.append_assoc] using
            joinTrace start (joinTrace countRun (joinTrace middle tail))

#print axioms remaining_equal

theorem variance_overflow_equal : ExpectedVariance := by
  intro base s readable writable executable e _ _ valid overflow
  obtain ⟨q, front, pc, mem, live, _, _, _, _, sp, zf, saved, amb⟩ :=
    reachGuard base s readable writable executable e valid
  have outcome : result (inputs s) = (2, none) := by
    rw [referenceEquation, if_pos (Or.inr overflow)]
  have dst : address base 23 + 2#64 + (↑(77 : Int) : Word) = address base 102 := by
    change address base 23 + 2#64 + 77#64 = _
    rw [nextPC base 23 2, nextPC base 25 77]
  have condition : Cc.eval .ne q.flags = true := by
    rw [show Cc.eval .ne q.flags = !q.flags.zf from rfl, zf, beq_eq_false_iff_ne.mpr overflow]
    rfl
  obtain ⟨t, tail, tMem, norm⟩ := rejectBranch base s q readable writable executable e 23 .ne 77
    (by decide +kernel) dst pc mem live sp saved amb outcome condition
  exact ⟨t, joinTrace front tail, tMem, norm, rfl⟩

#print axioms variance_overflow_equal

end Quic.PTOPeriodUncapped.X86_64
