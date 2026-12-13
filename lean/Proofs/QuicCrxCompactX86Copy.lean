import Proofs.QuicCrxCompactX86Count

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

def writeAt (base : Word) (off width : Nat) (a : Word) (n : Nat) : Observation :=
  ⟨⟨.fetch, offset base off, width⟩, [⟨.write, a, n⟩], []⟩

def copyIteration (base src dst : Word) : List Observation :=
  [idle base 205 3, idle base 208 2, readAt base 210 5 src 1, writeAt base 215 3 dst 1,
    idle base 218 3, idle base 221 2]

def compared (base : Word) (s : State) : State :=
  {s with cpu := {s.cpu with flags := Flags.sub .q s.cpu.regs.rcx s.cpu.regs.rdx s.cpu.flags, rip := offset base 208}}

def copied (base : Word) (s : State) : State :=
  let src := s.cpu.regs.r11 + s.cpu.regs.rcx
  let dst := s.cpu.regs.rsi + s.cpu.regs.rcx
  let flags := (compared base s).cpu.flags
  let old := s.cpu.regs
  let regs := {old with rax := (s.cpu.mem.read src).zeroExtend 64, rcx := old.rcx+1}
  let mem := s.cpu.mem.write dst (s.cpu.mem.read src)
  let nextFlags := Flags.inc .q old.rcx flags
  {s with cpu := {s.cpu with regs := regs, rip := offset base 205, flags := nextFlags, mem := mem}}

theorem preserveImage {base : Word} {s : State} (img : Image base s) {p : Word}
    (apart : ∀ j : Fin x86Bytes.length, p ≠ offset base j) (v : BitVec 8) :
    Image base {s with cpu := {s.cpu with mem := s.cpu.mem.write p v}} := by
  intro j
  have old := img j
  exact ⟨by simpa [Mem.read, Mem.write, (Ne.symm (apart j)), apart j] using old.1, old.2⟩

private theorem qMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem loadMask (b : BitVec 8) :
    b.zeroExtend 64 &&& 255#64 &&& 4294967295#64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  have first : (255#64).getLsbD i = decide (i < 8) := by
    change ((BitVec.allOnes 8).setWidth 64).getLsbD i = _
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  have second : (4294967295#64).getLsbD i = decide (i < 32) := by
    change ((BitVec.allOnes 32).setWidth 64).getLsbD i = _
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  rw [first, second]
  by_cases small : i < 8
  · simp [small, show i < 32 by omega]
  · have zero : (b.zeroExtend 64).getLsbD i = false := by
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ i)]
      simp
    simp [zero]

private theorem byteMask (b : BitVec 8) : b &&& 255#8 = b := BitVec.and_allOnes

private theorem compareCopy {base : Word} {s : State} (live : s.cpu.ms = none)
    (pc : s.cpu.rip = offset base 205) :
    X86.step rows[47].2.2 s.cpu = (compared base s).cpu := by
  change X86.step ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ s.cpu = _
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
    qMask, compared, pc, offset, BitVec.add_assoc]

private theorem compareObserved {base : Word} {s : State} (pc : s.cpu.rip = offset base 205) :
    observe rows[47].2.2 s.cpu = idle base 205 3 := by
  change observe ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx),3⟩ s.cpu = _
  simp [observe, idle, pc]

theorem copyStop {base stop : Word} {s : State}
    (pc : s.cpu.rip = offset base 205) (img : Image base s) (live : s.cpu.ms = none)
    (away : ∀ i : Fin rows.length, offset base rows[i].1 ≠ stop)
    (endSafe : canonical (offset base 223) = true)
    (done : s.cpu.regs.rdx.toNat ≤ s.cpu.regs.rcx.toNat) :
    let t := {compared base s with cpu := {(compared base s).cpu with rip := offset base 223}}
    Chain (step base stop) s [idle base 205 3, idle base 208 2] t := by
  dsimp only
  let a := compared base s
  have next : X86.step rows[48].2.2 a.cpu = {a.cpu with rip := offset base 223} := by
    change X86.step ⟨.jcc .ae 13, 2⟩ a.cpu = _
    have taken : Cc.eval .ae a.cpu.flags = true := by
      simp [a, compared, Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask,
        qMask, Nat.not_lt.mpr done]
    have safe : canonical (base + 223#64) = true := endSafe
    simp [X86.step, Cpu.stopped, Op.lockIllegal, show a.cpu.ms = none from live,
      taken, Cpu.setRipChecked, Cpu.setRip, show a.cpu.rip = offset base 208 from rfl,
      offset, BitVec.add_assoc, safe]
  have aStep := atStep (s := s) (t := a) ⟨47, by decide⟩ img live pc (away _)
    (o := idle base 205 3) (compareObserved pc) (compareCopy live pc) rfl
  have bStep := atStep (s := a) (t := {a with cpu := {a.cpu with rip := offset base 223}}) ⟨48, by decide⟩
    img live rfl (away _) (o := idle base 208 2) rfl next rfl
  exact chainAppend aStep bStep

theorem copyOne {base stop : Word} {s : State}
    (pc : s.cpu.rip = offset base 205) (img : Image base s) (live : s.cpu.ms = none)
    (away : ∀ i : Fin rows.length, offset base rows[i].1 ≠ stop)
    (headSafe : canonical (offset base 205) = true)
    (more : s.cpu.regs.rcx.toNat < s.cpu.regs.rdx.toNat)
    (apart : ∀ j : Fin x86Bytes.length, s.cpu.regs.rsi + s.cpu.regs.rcx ≠ offset base j) :
    Chain (step base stop) s (copyIteration base (s.cpu.regs.r11 + s.cpu.regs.rcx)
      (s.cpu.regs.rsi + s.cpu.regs.rcx)) (copied base s) ∧ Image base (copied base s) := by
  let a := compared base s
  let b : State := {a with cpu := {a.cpu with rip := offset base 210}}
  let src := s.cpu.regs.r11 + s.cpu.regs.rcx
  let dst := s.cpu.regs.rsi + s.cpu.regs.rcx
  let byte := s.cpu.mem.read src
  let c : State := {b with cpu := {b.cpu with regs := {b.cpu.regs with rax := byte.zeroExtend 64}, rip := offset base 215}}
  let d : State := {c with cpu := {c.cpu with mem := s.cpu.mem.write dst byte, rip := offset base 218}}
  let nextRegs := {d.cpu.regs with rcx := s.cpu.regs.rcx+1}
  let e : State := {d with cpu := {d.cpu with regs := nextRegs, flags := Flags.inc .q s.cpu.regs.rcx a.cpu.flags, rip := offset base 221}}
  have cmp := compareCopy live pc
  have hB : X86.step rows[48].2.2 a.cpu = b.cpu := by
    change X86.step ⟨.jcc .ae 13, 2⟩ a.cpu = _
    have taken : Cc.eval .ae a.cpu.flags = false := by
      simp [a, compared, Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask, more]
    simp [X86.step, Cpu.stopped, Op.lockIllegal, show a.cpu.ms = none from live, b,
      taken, Cpu.setRip, show a.cpu.rip = offset base 208 from rfl, offset, BitVec.add_assoc]
  have hC : X86.step rows[49].2.2 b.cpu = c.cpu := by
    change X86.step ⟨.movx .zero .d .b .rax (.mem {base := some .r11, index := some .rcx}), 5⟩ b.cpu = _
    simp [X86.step, Cpu.stopped, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Scale.toVal, Value.zext,
      Mem.readSize, Mem.readN, live, c, b, a, compared, byte, src, offset, BitVec.add_assoc, loadMask]
  have hD : X86.step rows[50].2.2 c.cpu = d.cpu := by
    change X86.step ⟨.mov .b (.mem {base := some .rsi, index := some .rcx}) (.reg .rax), 3⟩ c.cpu = _
    simp [X86.step, Cpu.stopped, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
      Regs.get, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Scale.toVal, BitVec.and_allOnes, Mem.writeSize, Mem.writeN,
      live, d, c, b, a, compared, byte, dst, offset, BitVec.add_assoc, byteMask]
  have hE : X86.step rows[51].2.2 d.cpu = e.cpu := by
    change X86.step ⟨.un .inc .q (.reg .rcx), 3⟩ d.cpu = _
    simp [X86.step, Cpu.stopped, Op.lockIllegal, Operand.locked, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Value.trunc, Value.writeView, Size.mask, qMask, Flags.addResult, Regs.get, Regs.set,
      live, e, nextRegs, d, c, b, a, compared, offset, BitVec.add_assoc]
  have hFinish : X86.step rows[52].2.2 e.cpu = (copied base s).cpu := by
    change X86.step ⟨.jmp (.rel (-18)), 2⟩ e.cpu = _
    have safe : canonical (base + 205#64) = true := headSafe
    simp [X86.step, Cpu.stopped, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, live,
      copied, e, nextRegs, d, c, b, a, compared, src, dst, byte, offset, BitVec.add_assoc, safe]
  have dImage : Image base d := preserveImage img apart byte
  refine ⟨?_, dImage⟩
  have aStep := atStep (s := s) (t := a) ⟨47, by decide⟩ img live pc (away _)
    (o := idle base 205 3) (compareObserved pc) cmp rfl
  have bStep := atStep (s := a) (t := b) ⟨48, by decide⟩ img live rfl (away _)
    (o := idle base 208 2) rfl hB rfl
  have cStep := atStep (s := b) (t := c) ⟨49, by decide⟩ img live rfl (away _)
    (o := readAt base 210 5 src 1) (by
      change observe ⟨.movx .zero .d .b .rax (.mem {base := some .r11, index := some .rcx}),5⟩ b.cpu = _
      simp [observe, readAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal, b, a, compared, src]) hC rfl
  have dStep := atStep (s := c) (t := d) ⟨50, by decide⟩ img live rfl (away _)
    (o := writeAt base 215 3 dst 1) (by
      change observe ⟨.mov .b (.mem {base := some .rsi, index := some .rcx}) (.reg .rax),3⟩ c.cpu = _
      simp [observe, writeAt, Ea.addr, Ea.offset, Regs.get, Scale.toVal, c, b, a, compared, dst]) hD rfl
  have eStep := atStep (s := d) (t := e) ⟨51, by decide⟩ dImage live rfl (away _)
    (o := idle base 218 3) rfl hE rfl
  have fStep := atStep (s := e) (t := copied base s) ⟨52, by decide⟩ dImage live rfl (away _)
    (o := idle base 221 2) rfl hFinish rfl
  exact chainAppend aStep (chainAppend bStep (chainAppend cStep (chainAppend dStep (chainAppend eStep fStep))))

def copyTrace (base source target : Word) (i : Nat) : Nat → List Observation
  | 0 => [idle base 205 3, idle base 208 2]
  | n+1 => copyIteration base (offset source i) (offset target i) ++
      copyTrace base source target (i+1) n

theorem copyTraceLength (base source target : Word) (i n : Nat) :
    (copyTrace base source target i n).length = 6*n+2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [copyTrace, copyIteration, ih]; omega

structure CopyLoan (base src dst : Word) (i n : Nat) (s : State) : Prop where
  pc : s.cpu.rip = offset base 205
  live : s.cpu.ms = none
  image : Image base s
  index : s.cpu.regs.rcx.toNat = i
  length : s.cpu.regs.rdx.toNat = i+n
  source : s.cpu.regs.r11 = src
  target : s.cpu.regs.rsi = dst
  destInj : ∀ j k, i ≤ j → j < k → k < i+n → offset dst j ≠ offset dst k
  sourceAhead : ∀ j k, i ≤ j → j ≤ k → k < i+n → offset dst j ≠ offset src k
  code : ∀ j (k : Fin x86Bytes.length), i ≤ j → j < i+n → offset dst j ≠ offset base k

structure CopyResult (base src dst : Word) (i n : Nat) (s t : State) : Prop where
  pc : t.cpu.rip = offset base 223
  live : t.cpu.ms = none
  image : Image base t
  regs : {t.cpu.regs with rax := s.cpu.regs.rax, rcx := s.cpu.regs.rcx} = s.cpu.regs
  shell : {t.cpu with regs := s.cpu.regs, rip := s.cpu.rip, flags := s.cpu.flags, mem := s.cpu.mem} = s.cpu
  df : t.cpu.flags.df = s.cpu.flags.df
  outside : {t with cpu := s.cpu} = s
  copied : ∀ j, i ≤ j → j < i+n → t.cpu.mem.read (offset dst j) = s.cpu.mem.read (offset src j)
  unchanged : ∀ p, (∀ j, i ≤ j → j < i+n → p ≠ offset dst j) → t.cpu.mem.read p = s.cpu.mem.read p

theorem copyLoop {base stop src dst : Word} {s : State} {i n : Nat}
    (loan : CopyLoan base src dst i n s)
    (away : ∀ j : Fin rows.length, offset base rows[j].1 ≠ stop)
    (headSafe : canonical (offset base 205) = true)
    (endSafe : canonical (offset base 223) = true) :
    ∃ t, Chain (step base stop) s (copyTrace base src dst i n) t ∧
      CopyResult base src dst i n s t := by
  induction n generalizing s i with
  | zero =>
    let a := compared base s
    let t : State := {a with cpu := {a.cpu with rip := offset base 223}}
    refine ⟨t, copyStop loan.pc loan.image loan.live away endSafe (by rw [loan.index, loan.length]; omega),
      rfl, loan.live, loan.image, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases s; rfl
    · cases s; rfl
    · simp [t, a, compared, Flags.sub, Flags.fromResult]
    · cases s; rfl
    · intro j low high
      omega
    · intros; rfl
  | succ n ih =>
    let a := copied base s
    have srcAddr : s.cpu.regs.r11 + s.cpu.regs.rcx = offset src i := by
      unfold offset
      rw [← loan.index, BitVec.ofNat_toNat, loan.source]
      rfl
    have dstAddr : s.cpu.regs.rsi + s.cpu.regs.rcx = offset dst i := by
      unfold offset
      rw [← loan.index, BitVec.ofNat_toNat, loan.target]
      rfl
    have step := copyOne loan.pc loan.image loan.live away headSafe
      (by rw [loan.index, loan.length]; omega)
      (by intro j; rw [dstAddr]; exact loan.code i j (by omega) (by omega))
    have memory : a.cpu.mem = s.cpu.mem.write (offset dst i) (s.cpu.mem.read (offset src i)) := by
      change s.cpu.mem.write (s.cpu.regs.rsi+s.cpu.regs.rcx) (s.cpu.mem.read (s.cpu.regs.r11+s.cpu.regs.rcx)) = _
      rw [srcAddr, dstAddr]
    have idx : a.cpu.regs.rcx.toNat = i+1 := by
      have hi := s.cpu.regs.rdx.isLt
      rw [loan.length] at hi
      change (s.cpu.regs.rcx+1#64).toNat = _
      rw [BitVec.toNat_add, loan.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2^64 by decide),
        Nat.mod_eq_of_lt (by omega)]
    have len : a.cpu.regs.rdx.toNat = i+1+n := by
      change s.cpu.regs.rdx.toNat = _
      rw [loan.length]
      omega
    have next : CopyLoan base src dst (i+1) n a :=
      ⟨rfl, loan.live, step.2, idx, len, loan.source, loan.target,
        fun j k lo before hi => loan.destInj j k (by omega) before (by omega),
        fun j k lo before hi => loan.sourceAhead j k (by omega) before (by omega),
        fun j k lo hi => loan.code j k (by omega) (by omega)⟩
    obtain ⟨t, later, facts⟩ := ih next
    have first := step.1
    rw [srcAddr, dstAddr] at first
    refine ⟨t, chainAppend first later, facts.pc, facts.live, facts.image, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have eq := congrArg (fun r : Regs => {r with rax := s.cpu.regs.rax, rcx := s.cpu.regs.rcx}) facts.regs
      exact eq.trans (by cases s; rfl)
    · have eq := congrArg (fun c : Cpu =>
        {c with regs := s.cpu.regs, rip := s.cpu.rip, flags := s.cpu.flags, mem := s.cpu.mem}) facts.shell
      exact eq.trans (by cases s; rfl)
    · rw [facts.df]
      simp [a, copied, compared, Flags.inc, Flags.add, Flags.sub, Flags.fromResult]
    · have eq := congrArg (fun c : State => {c with cpu := s.cpu}) facts.outside
      exact eq.trans (by cases s; rfl)
    · intro j lo hi
      by_cases atStart : j = i
      · subst j
        rw [facts.unchanged (offset dst i) (fun j jlo jhi =>
          loan.destInj i j (by omega) (by omega) (by omega)), memory]
        simp [Mem.write, Mem.read]
      · rw [facts.copied j (by omega) (by omega), memory]
        have apart := (loan.sourceAhead i j (by omega) (by omega) hi).symm
        simp [Mem.write, Mem.read, List.find?_cons, apart, Ne.symm apart]
    · intro p notWritten
      rw [facts.unchanged p (fun j lo hi => notWritten j (by omega) (by omega)), memory]
      have apart := notWritten i (by omega) (by omega)
      simp [Mem.write, Mem.read, List.find?_cons, apart, Ne.symm apart]

end Quic.CrxCompact.X86_64
