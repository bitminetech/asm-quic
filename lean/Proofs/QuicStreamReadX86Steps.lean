import Proofs.QuicStreamReadX86Fetch

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def idle (base : Address) (i n : Nat) : Access := ⟨site base i, n, none, none⟩
def readAt (base : Address) (i n : Nat) (a : Address) (width : Nat := 8) : Access :=
  ⟨site base i, n, some (a, width), none⟩
def writeAt (base : Address) (i n : Nat) (a : Address) : Access :=
  ⟨site base i, n, none, some (a, 1)⟩

def toSite (base : Address) (i : Nat) (s : Cpu) : Cpu := {s with rip := site base i}

def put (base : Address) (i : Nat) (s : Cpu) (r : GPR) (v : Val) : Cpu :=
  toSite base i {s with regs := s.regs.set r v}

def setFlags (base : Address) (i : Nat) (s : Cpu) (f : Flags) : Cpu :=
  toSite base i {s with flags := f}

def add (base : Address) (i : Nat) (s : Cpu) (dst : GPR) (src : Val) : Cpu :=
  put base i {s with flags := Flags.add .q (s.regs.get dst) src s.flags} dst (s.regs.get dst + src)

def sub (base : Address) (i : Nat) (s : Cpu) (dst : GPR) (src : Val) : Cpu :=
  put base i {s with flags := Flags.sub .q (s.regs.get dst) src s.flags} dst (s.regs.get dst - src)

def testWord (base : Address) (i : Nat) (s : Cpu) (a b : Val) : Cpu :=
  let (af, after) := s.undefBit
  setFlags base i after (Flags.logic .q (a &&& b) af s.flags)

def shift62 (base : Address) (i : Nat) (s : Cpu) (dst : GPR) : Cpu :=
  let a := s.regs.get dst
  let (cf, o1) := s.oracle.draw
  let (ofl, o2) := o1.draw
  let (af, o3) := o2.draw
  let v := a >>> 62
  put base i {s with flags := Flags.shiftFlags .shr .q a v 62 cf ofl af s.flags, oracle := o3} dst v

theorem Ready.replaceCpu {base stop : Address} {s : State} (h : Ready base stop s)
    (t : Cpu) (mem : t.mem = s.cpu.mem) (live : t.ms = none) :
    Ready base stop {s with cpu := t} := by
  refine ⟨?_, live, h.apart, h.canonical⟩
  intro j hj
  exact ⟨mem ▸ (h.loaded j hj).1, (h.loaded j hj).2⟩

theorem Loaded.ready {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s) :
    Ready l.actualEntry (continuation l) s := by
  have bound : ∀ i : Fin offsets.length, offsets[i.val] + 1 ≤ X86_64.image.length := by decide +kernel
  refine ⟨h.image, h.live, ?_, fun i => h.canonicalCode _ (by have h := bound i; omega)⟩
  intro i eq
  apply h.geometry.resume
  change (codeRegion os.profile (key l s)).Contains (continuation l)
  rw [← eq]
  have size : (codeRegion os.profile (key l s)).size = X86_64.image.length := by cases os <;> rfl
  have v := h.geometry.validReads (codeRegion os.profile (key l s)) (by simp [readLoans])
  exact (address_within _ v offsets[i.val] 1 (by decide) (size.symm ▸ bound i)).contains (by decide)

theorem localPC (base : Val) (i k n : Nat)
    (delta : BitVec 64) (off : BitVec.ofNat 64 offsets[i]! + BitVec.ofNat 64 n + delta =
      BitVec.ofNat 64 offsets[k]!) :
    address (site base i) n + delta = site base k := by
  simp only [address, site, BitVec.add_assoc, off]

theorem nextPC (base : Val) (i n : Nat) (h : offsets[i]! + n = offsets[i+1]!) :
    address (site base i) n = site base (i+1) := by
  unfold site
  rw [address_add, h]

theorem stepBranch {base stop : Address} {s : State} {i j : Nat}
    (hi : i < offsets.length) (hj : j < offsets.length) (cc : Cc) (disp : Val) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.jcc cc disp, n⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (fall : offsets[i]! + n = offsets[i+1]!)
    (taken : BitVec.ofNat 64 offsets[i]! + BitVec.ofNat 64 n + disp = BitVec.ofNat 64 offsets[j]!) :
    Walk base stop [idle base i n] s
      {s with cpu := toSite base (if cc.eval s.cpu.flags then j else i+1) s.cpu} := by
  apply stepLocal hi ready here ins
  · simp [observe, idle, here]
  · have safe := ready.canonical ⟨j,hj⟩
    rw [atSite_eq] at safe
    have loc : address s.cpu.rip n + disp = site base j := by rw [here, localPC _ _ _ _ _ taken]
    have advance : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ fall]
    have branch : X86.step ⟨.jcc cc disp, n⟩ s.cpu =
        {s.cpu with rip := if cc.eval s.cpu.flags then address s.cpu.rip n + disp else address s.cpu.rip n} := by
      have ok : canonical (address s.cpu.rip n + disp) = true := loc ▸ safe
      simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, address] at *
      split <;> simp_all
    rw [branch, loc, advance]
    split <;> rfl

theorem stepJump {base stop : Address} {s : State} {i j : Nat}
    (hi : i < offsets.length) (hj : j < offsets.length) (disp : Val) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.jmp (.rel disp), n⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (taken : BitVec.ofNat 64 offsets[i]! + BitVec.ofNat 64 n + disp = BitVec.ofNat 64 offsets[j]!) :
    Walk base stop [idle base i n] s {s with cpu := toSite base j s.cpu} := by
  apply stepLocal hi ready here ins
  · simp [observe, idle, here]
  · have safe := ready.canonical ⟨j,hj⟩
    rw [atSite_eq] at safe
    have loc : address s.cpu.rip n + disp = site base j := by rw [here, localPC _ _ _ _ _ taken]
    have ok : canonical (address s.cpu.rip n + disp) = true := loc ▸ safe
    simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, address] at *
    simp [toSite, loc, safe, ready.live]

theorem belowQ (a b : Val) (f : Flags) : (Flags.sub .q a b f).cf = decide (a < b) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, allOnes, BitVec.lt_def]

theorem equalQ (a b : Val) (f : Flags) : (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Value.trunc, Size.mask, allOnes]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor <;> intro h <;> bv_omega

theorem logicalZero (a : Val) (f : Flags) (af : Bool) :
    (Flags.logic .q a af f).zf = (a == 0#64) := by
  simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, allOnes]

theorem stepReturn {base stop : Address} {s : State} {i : Nat}
    (hi : i < offsets.length) (ins : (encodings[i]'(by exact hi)).2 = ⟨.ret, 1⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (slot : s.cpu.mem.readSize .q s.cpu.regs.rsp = stop) (safe : canonical stop = true) :
    Walk base stop [readAt base i 1 s.cpu.regs.rsp] s
      {s with cpu := {s.cpu with regs := s.cpu.regs.set .rsp (s.cpu.regs.rsp + 8#64), rip := stop}} := by
  apply stepLocal hi ready here ins
  · simp [observe, readAt, here]
  · simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
      Regs.get, Value.writeView, slot, safe]

theorem regMemQ (s : Cpu) (ea : Ea) (pc : Address) :
    s.readOperand .q pc (.mem ea) = s.mem.readSize .q (ea.addr s pc) := by
  simp [Cpu.readOperand, Cpu.readMem, Value.trunc, Size.mask, allOnes]

theorem regQ (s : Cpu) (r : GPR) (pc : Address) :
    s.readOperand .q pc (.reg r) = s.regs.get r := by
  simp [Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, allOnes]

theorem immQ (s : Cpu) (v : Val) (pc : Address) :
    s.readOperand .q pc (.imm v) = v := by
  simp [Cpu.readOperand, Value.trunc, Size.mask, allOnes]

theorem stepMov {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (dst : GPR) (src : Operand) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.mov .q (.reg dst) src, n⟩)
    (valid : src.locked = false)
    (form : wellFormed2 (.reg dst) src = true)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [observe ⟨.mov .q (.reg dst) src, n⟩ s.cpu] s
      {s with cpu := put base (i+1) s.cpu dst (s.cpu.readOperand .q (site base (i+1)) src)} := by
  apply stepLocal hi ready here ins rfl
  have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
  unfold address at pc
  simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, valid, form, show (Operand.reg dst).locked = false from rfl, Operand.isMem, Cpu.writeOperand, Cpu.setReg,
    Cpu.setRip, Value.writeView, Value.trunc, Size.mask, allOnes, pc, put, toSite]

theorem stepAddQ {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (dst : GPR) (src : Operand) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.bin .add .q (.reg dst) src, n⟩)
    (valid : src.locked = false)
    (form : wellFormed2 (.reg dst) src = true)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [observe ⟨.bin .add .q (.reg dst) src, n⟩ s.cpu] s
      {s with cpu := add base (i+1) s.cpu dst (s.cpu.readOperand .q (site base (i+1)) src)} := by
  apply stepLocal hi ready here ins rfl
  have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
  unfold address at pc
  simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, valid, form, show (Operand.reg dst).locked = false from rfl, Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, Size.mask, allOnes, Flags.addResult, regQ, pc,
    add, put, toSite]

theorem stepSubQ {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (dst : GPR) (src : Operand) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.bin .sub .q (.reg dst) src, n⟩)
    (valid : src.locked = false)
    (form : wellFormed2 (.reg dst) src = true)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [observe ⟨.bin .sub .q (.reg dst) src, n⟩ s.cpu] s
      {s with cpu := sub base (i+1) s.cpu dst (s.cpu.readOperand .q (site base (i+1)) src)} := by
  apply stepLocal hi ready here ins rfl
  have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
  unfold address at pc
  simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, valid, form, show (Operand.reg dst).locked = false from rfl, Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, Size.mask, allOnes, Flags.subResult, regQ, pc,
    sub, put, toSite]

theorem stepCmpQ {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (a b : GPR) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.bin .cmp .q (.reg a) (.reg b), n⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [idle base i n] s
      {s with cpu := (setFlags base (i+1) s.cpu
          (Flags.sub .q (s.cpu.regs.get a) (s.cpu.regs.get b) s.cpu.flags))} := by
  apply stepLocal hi ready here ins
  · simp [observe, idle, here]
  · have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
    unfold address at pc
    simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes, pc,
      setFlags, toSite]

theorem stepTestQ {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (a : GPR) (b : Operand) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.bin .test .q (.reg a) b, n⟩)
    (valid : b.locked = false)
    (form : wellFormed2 (.reg a) b = true)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [observe ⟨.bin .test .q (.reg a) b, n⟩ s.cpu] s
      {s with cpu := (testWord base (i+1) s.cpu (s.cpu.regs.get a)
          (s.cpu.readOperand .q (site base (i+1)) b))} := by
  apply stepLocal hi ready here ins rfl
  have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
  unfold address at pc
  simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, valid, form, show (Operand.reg a).locked = false from rfl, Cpu.getReg, Cpu.undefBit,
    Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes, pc, testWord, setFlags, toSite]
  rw [regQ]

theorem stepShift62 {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (d : GPR) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.shift .shr .q (.reg d) (.imm8 62), n⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [idle base i n] s {s with cpu := shift62 base (i+1) s.cpu d} := by
  apply stepLocal hi ready here ins
  · simp [observe, idle, here]
  · have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
    unfold address at pc
    simp [shift62, put, toSite, X86.step, Cpu.stopped, ready.live, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Value.writeView, Value.trunc, Size.mask, allOnes, Cpu.undefBit, pc]
    rfl

theorem stepLea {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (d : GPR) (ea : Ea) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.lea .q d ea, n⟩) (plain : ea.lock = false)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [idle base i n] s
      {s with cpu := put base (i+1) s.cpu d (ea.offset s.cpu (site base (i+1)))} := by
  apply stepLocal hi ready here ins
  · simp [observe, idle, here]
  · have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
    unfold address at pc
    simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, plain, Cpu.setReg, Cpu.setRip,
      Value.writeView, Value.trunc, Size.mask, allOnes, pc, put, toSite]

theorem stepChoose {base stop : Address} {s : State} {i j : Nat}
    (hi : i < offsets.length) (hj : j < offsets.length) (cc : Cc) (disp : Val) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.jcc cc disp, n⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (fall : offsets[i]! + n = offsets[i+1]!)
    (taken : BitVec.ofNat 64 offsets[i]! + BitVec.ofNat 64 n + disp = BitVec.ofNat 64 offsets[j]!)
    (p : Prop) [Decidable p] (condition : cc.eval s.cpu.flags = decide p) :
    Walk base stop [idle base i n] s
      {s with cpu := toSite base (if p then j else i+1) s.cpu} := by
  simpa only [condition, decide_eq_true_eq] using stepBranch hi hj cc disp n ins ready here fall taken

def xorZero (base : Address) (i : Nat) (s : Cpu) (d : GPR) : Cpu :=
  put base i {s.undefBit.2 with flags := Flags.logic .d 0 s.undefBit.1 s.flags} d 0

theorem stepXorZero {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (d : GPR) (n : Nat)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.bin .xor .d (.reg d) (.reg d), n⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [idle base i n] s {s with cpu := xorZero base (i+1) s.cpu d} := by
  apply stepLocal hi ready here ins
  · simp [observe, idle, here]
  · have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
    unfold address at pc
    simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Value.writeView, Value.trunc, Size.mask, Cpu.undefBit, xorZero, put, toSite, pc]

theorem stepWordStatus {base stop : Address} {s : State} {i : Nat} (hi : i < offsets.length)
    (n : Nat) (v : Val)
    (ins : (encodings[i]'(by exact hi)).2 = ⟨.mov .d (.reg .rax) (.imm v), n⟩)
    (ready : Ready base stop s) (here : s.cpu.rip = site base i)
    (next : offsets[i]! + n = offsets[i+1]!) :
    Walk base stop [idle base i n] s {s with cpu := put base (i+1) s.cpu .rax (Value.trunc .d v)} := by
  apply stepLocal hi ready here ins
  · simp [observe, idle, here]
  · have pc : address s.cpu.rip n = site base (i+1) := by rw [here, nextPC _ _ _ next]
    unfold address at pc
    simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Value.writeView, Value.trunc, Size.mask, put, toSite, pc, BitVec.and_assoc]

def copiedInput (base : Address) (s : Cpu) : Cpu :=
  put base 52 s .r10 (Value.writeView .b s.regs.r10 ((s.mem.read s.regs.rax).zeroExtend 64))

def copiedOutput (base : Address) (s : Cpu) : Cpu :=
  toSite base 53 {s with mem := s.mem.write s.regs.r8 (s.regs.r10.setWidth 8)}

theorem stepCopyLoad {base stop : Address} {s : State}
    (ready : Ready base stop s) (here : s.cpu.rip = site base 51) :
    Walk base stop [readAt base 51 3 s.cpu.regs.rax 1] s
      {s with cpu := copiedInput base s.cpu} := by
  apply stepLocal (i := 51) (by decide) ready here (ins := ⟨.mov .b (.reg .r10) (.mem {base := some .rax}),3⟩) rfl
  · simp [observe, Ea.addr, Ea.offset, Regs.get, here, readAt]
  · have pc : s.cpu.rip + 3#64 = site base 52 := here ▸ nextPC base 51 3 (by decide)
    simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get,
      Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Mem.readSize, Mem.readN,
      copiedInput, put, toSite, pc]

theorem stepCopyStore {base stop : Address} {s : State}
    (ready : Ready base stop s) (here : s.cpu.rip = site base 52) :
    Walk base stop [writeAt base 52 3 s.cpu.regs.r8] s
      {s with cpu := copiedOutput base s.cpu} := by
  apply stepLocal (i := 52) (by decide) ready here (ins := ⟨.mov .b (.mem {base := some .r8}) (.reg .r10),3⟩) rfl
  · simp [observe, Ea.addr, Ea.offset, Regs.get, here, writeAt]
  · have pc : s.cpu.rip + 3#64 = site base 53 := here ▸ nextPC base 52 3 (by decide)
    simp [X86.step, Cpu.stopped, ready.live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Regs.get, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Mem.writeSize,
      Mem.writeN, copiedOutput, toSite, pc]
    exact congrArg (s.cpu.mem.write s.cpu.regs.r8) BitVec.and_allOnes

end Quic.StreamRead.X86_64
