import Proofs.QuicCrxCompactX86Publish

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def prepTrace (base : Word) : List Observation :=
  [idle base 196 3, idle base 199 2, idle base 201 4]

theorem copyPrepare {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 196) :
    ∃ t, Chain ((machine os).step l) u (prepTrace l.actualEntry) t ∧
      t.cpu.rip = offset l.actualEntry 205 ∧
      t.cpu.regs = {u.cpu.regs with
        rdx := u.cpu.regs.rdx - u.cpu.regs.r9
        rcx := 0
        r11 := u.cpu.regs.rsi + u.cpu.regs.r9} ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let len := u.cpu.regs.rdx - u.cpu.regs.r9
  let src := u.cpu.regs.rsi + u.cpu.regs.r9
  let a := withPC (withFlags (withRegs u {u.cpu.regs with rdx := len})
    (Flags.sub .q u.cpu.regs.rdx u.cpu.regs.r9 u.cpu.flags)) (offset base 199)
  let xor : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  let b : State := {a with cpu := X86.step xor a.cpu}
  let t := withPC (withRegs b {b.cpu.regs with r11 := src}) (offset base 205)
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have first := atStep (base := base) (stop := resume l) (s := u) (t := a) ⟨44, by decide⟩
    image live pc (bodyAway entry _) (o := idle base 196 3)
    (by change observe ⟨.bin .sub .q (.reg .rdx) (.reg .r9), 3⟩ u.cpu = _;
        simp [observe, idle, pc, base])
    (by change X86.step ⟨.bin .sub .q (.reg .rdx) (.reg .r9), 3⟩ u.cpu = _
        simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
          Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
          Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, Flags.subResult, mask, a, len,
          withPC, withRegs, withFlags, pc, base, offset, BitVec.add_assoc]) rfl
  have second := atStep (base := base) (stop := resume l) (s := a) (t := b) ⟨45, by decide⟩
    image live rfl (bodyAway entry _) (o := idle base 199 2) rfl rfl rfl
  have bRegs : b.cpu.regs = {u.cpu.regs with rdx := len, rcx := 0} := by
    simp [b, a, xor, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, withPC, withRegs, withFlags]
  have bPC : b.cpu.rip = offset base 201 := by
    simp [b, a, xor, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, withPC, withRegs, withFlags,
      offset, BitVec.add_assoc]
  have bCore : {b.cpu with regs := u.cpu.regs, rip := u.cpu.rip, flags := u.cpu.flags, oracle := u.cpu.oracle} = u.cpu := by
    simp [b, a, xor, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, withPC, withRegs, withFlags]
    cases h : u.cpu
    simp_all
  have bLive : b.cpu.ms = none := (congrArg Cpu.ms bCore).trans live
  have bMem : b.cpu.mem = u.cpu.mem := by
    have eq := congrArg Cpu.mem bCore
    exact eq
  have bImage : Image base b := by
    intro k
    rw [bMem]
    exact image k
  have third := atStep (base := base) (stop := resume l) (s := b) (t := t) ⟨46, by decide⟩ bImage bLive
    bPC (bodyAway entry _) (o := idle base 201 4)
    (by change observe ⟨.lea .q .r11 {base := some .rsi, index := some .r9}, 4⟩ b.cpu = _;
        simp [observe, idle, bPC])
    (by change X86.step ⟨.lea .q .r11 {base := some .rsi, index := some .r9}, 4⟩ b.cpu = _
        simp [X86.step, Cpu.stopped, bLive, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset,
          Regs.get, Regs.set, Scale.toVal, Value.writeView, withPC, withRegs, t, src, bPC, bRegs, offset,
          BitVec.add_assoc]) rfl
  refine ⟨t, chainAppend first (chainAppend second third), rfl, ?_, bMem, bLive, ?_, ?_, rfl⟩
  · dsimp only [t, withPC, withRegs]
    rw [bRegs]
  · dsimp only [t, withPC, withRegs]
    rw [bRegs]
    simpa only [bMem] using bCore
  · simp [t, b, a, xor, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem,
      wellFormed2, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, withPC, withRegs,
      withFlags, Flags.logic, Flags.sub, Flags.fromResult]

def payloadView (m : Bytes) (block : Word) (taken length : Nat) : Bytes :=
  fun p =>
    let i := (p-block).toNat
    if i < length then m (offset block (taken+i)) else m p

theorem copyPayload {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 205)
    (taken length : Nat) (pos : 0 < taken) (room : taken+length ≤ Quic.Reference.CrxCompact.capacity)
    (cursor : u.cpu.regs.rcx = 0) (len : u.cpu.regs.rdx.toNat = length)
    (block : u.cpu.regs.rsi = (key l s).block)
    (source : u.cpu.regs.r11 = offset (key l s).block taken) :
    ∃ t, Chain ((machine os).step l) u
      (copyTrace l.actualEntry (offset (key l s).block taken) (key l s).block 0 length) t ∧
      t.cpu.rip = offset l.actualEntry 223 ∧ t.cpu.ms = none ∧ Image l.actualEntry t ∧
      t.cpu.regs.r8 = u.cpu.regs.r8 ∧ t.cpu.regs.r9 = u.cpu.regs.r9 ∧
      t.cpu.mem.read = payloadView u.cpu.mem.read (key l s).block taken length ∧ frame u t := by
  let k := key l s
  let im := linkedImage os.profile
  have g : Geometry os.profile im k := entry.2.1
  have code := g.readValid (codeLoan im k) (by simp [reads])
  have size : (codeLoan im k).size = x86Bytes.length := by cases os <;> rfl
  have inj (i j : Nat) (neq : i ≠ j) (hi : i < Quic.Reference.CrxCompact.capacity)
      (hj : j < Quic.Reference.CrxCompact.capacity) : offset k.block i ≠ offset k.block j := by
    intro eq
    have valid := g.blockValid
    change k.block.toNat + Quic.Reference.CrxCompact.capacity ≤ 2^64 at valid
    have nat := congrArg BitVec.toNat eq
    rw [offsetNat k.block i (by omega), offsetNat k.block j (by omega)] at nat
    exact neq (by omega)
  have loan : CopyLoan k.entry (offset k.block taken) k.block 0 length u := by
    refine ⟨pc, live, image, by simp [cursor], by simpa using len, source, block, ?_, ?_, ?_⟩
    · intro i j _ earlier bound
      exact inj i j (by omega) (by omega) (by omega)
    · intro i j _ earlier bound
      rw [offsetAdd]
      exact inj i (taken+j) (by omega) (by omega) (by omega)
    · intro i j _ bound eq
      have hb := fitContains (offsetFits (blockLoan k) g.blockValid i 1
        (by change i+1 ≤ Quic.Reference.CrxCompact.capacity; omega) (by decide) .write)
      have hc := fitContains (offsetFits (codeLoan im k) code j 1
        (by rw [size]; exact j.isLt) (by decide) .fetch)
      exact g.blockReadSeparate _ (by simp [reads]) _ hb (eq ▸ hc)
  obtain ⟨t, run, out⟩ := copyLoop loan (bodyAway entry) (entry.1.canonicalCode 205 (by decide))
    (entry.1.canonicalCode 223 (by decide))
  have r8 : t.cpu.regs.r8 = u.cpu.regs.r8 := by
    have r := congrArg Regs.r8 out.regs
    exact r
  have r9 : t.cpu.regs.r9 = u.cpu.regs.r9 := by
    have r := congrArg Regs.r9 out.regs
    exact r
  refine ⟨t, run, out.pc, out.live, out.image, r8, r9, ?_, ?_, out.df, out.outside⟩
  · funext p
    let i := (p-k.block).toNat
    have atI : p = offset k.block i := by
      unfold offset
      rw [show BitVec.ofNat 64 i = p-k.block from BitVec.ofNat_toNat 64 (p-k.block)]
      bv_omega
    change t.cpu.mem.read p = if i < length then u.cpu.mem.read (offset k.block (taken+i)) else u.cpu.mem.read p
    by_cases moved : i < length
    · rw [if_pos moved, atI]
      simpa only [offsetAdd] using out.copied i (Nat.zero_le i) (by simpa using moved)
    · rw [if_neg moved]
      apply out.unchanged
      intro j _ hj eq
      rw [atI] at eq
      unfold offset at eq
      have o : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
      have nat := congrArg BitVec.toNat o
      have hi := (p-k.block).isLt
      change i < 2^64 at hi
      have cap : Quic.Reference.CrxCompact.capacity < 2^64 := by decide
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at nat
      omega
  · let reset (r : Regs) := {r with
      rax := u.cpu.regs.rax, rcx := u.cpu.regs.rcx, rdx := u.cpu.regs.rdx, rsp := u.cpu.regs.rsp
      r8 := u.cpu.regs.r8, r9 := u.cpu.regs.r9, r10 := u.cpu.regs.r10, r11 := u.cpu.regs.r11}
    have re := congrArg reset out.regs
    have exactRegs : reset t.cpu.regs = u.cpu.regs := re.trans (by unfold reset; cases u.cpu.regs; rfl)
    change {t.cpu with
      regs := reset t.cpu.regs, rip := u.cpu.rip, flags := u.cpu.flags
      mem := u.cpu.mem, oracle := u.cpu.oracle} = u.cpu
    rw [exactRegs]
    have eq := congrArg (fun c : Cpu => {c with oracle := u.cpu.oracle}) out.shell
    exact eq.trans (by cases u.cpu; rfl)

end Quic.CrxCompact.X86_64
