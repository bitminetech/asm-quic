import Expected.QuicSetLossTimerRFCX86_64CreditBody
import Proofs.QuicSetLossTimerRFCX86_64Credit
import Proofs.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.SetLossTimer.X86_64 (observe)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem credit_body_equal : CreditBodyExpected := by
  intro base s live pc img commit
  let i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2352}), 7⟩
  let i1 : Instr := ⟨.mov .d (.reg .rcx) (.imm 3), 5⟩
  let i2 : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩
  let i3 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2360}), 7⟩
  let i4 : Instr := ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
  let i5 : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1200), 7⟩
  let i6 : Instr := ⟨.bin .adc .q (.reg .r10) (.imm 0), 4⟩
  let i7 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  let i8 : Instr := ⟨.bin .sbb .q (.reg .rdx) (.reg .r10), 3⟩
  let i9 : Instr := ⟨.jcc .b 258, 6⟩
  have decode0 : decode (image.drop 116) = some i0 := by decide +kernel
  have decode1 : decode (image.drop 123) = some i1 := by decide +kernel
  have decode2 : decode (image.drop 128) = some i2 := by decide +kernel
  have decode3 : decode (image.drop 131) = some i3 := by decide +kernel
  have decode4 : decode (image.drop 138) = some i4 := by decide +kernel
  have decode5 : decode (image.drop 141) = some i5 := by decide +kernel
  have decode6 : decode (image.drop 148) = some i6 := by decide +kernel
  have decode7 : decode (image.drop 152) = some i7 := by decide +kernel
  have decode8 : decode (image.drop 155) = some i8 := by decide +kernel
  have decode9 : decode (image.drop 158) = some i9 := by decide +kernel
  let a := step i0 s
  let b := step i1 a
  let c := step i2 b
  let d := step i3 c
  let e := step i4 d
  let f := step i5 e
  let g := step i6 f
  let h := step i7 g
  let j := step i8 h
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have sem0 : a = {s with rip := base + 123, regs := {s.regs with rax := creditRead s}} := by
    simp [a, i0, step, Cpu.stopped, live, pc, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, ones, Ea.addr, Ea.offset, creditRead, receiveOffset,
      BitVec.add_assoc]
  have sem1 : b = {a with rip := base + 128, regs := {a.regs with rcx := 3}} := by
    simp [b, i1, step, Cpu.stopped, sem0, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, BitVec.add_assoc]
  let product := Value.mulPair .q (creditRead s) 3
  let a1 := b.undefBit
  let a2 := a1.2.undefBit
  let a3 := a2.2.undefBit
  let a4 := a3.2.undefBit
  have sem2 : c = {b with
      rip := base + 131,
      regs := {b.regs with rax := product.1, rdx := product.2},
      flags := Flags.mulFlags (Value.mulOverflow .q (creditRead s) 3)
        a1.1 a2.1 a3.1 a4.1 b.flags, oracle := a4.2.oracle} := by
    simp [c, i2, step, Cpu.stopped, sem1, sem0, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, ones, product, BitVec.add_assoc,
      a1, a2, a3, a4]
  have sem3 : d = {c with rip := base + 138, regs := {c.regs with rcx := creditSent s}} := by
    simp [d, i3, step, Cpu.stopped, sem2, sem1, sem0, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, ones, Ea.addr, Ea.offset, creditSent, transmitOffset,
      BitVec.add_assoc]
  have sem4 : e = {d with
      rip := base + 141, regs := {d.regs with r10 := 0},
      flags := Flags.logic .d 0 d.undefBit.1 d.flags, oracle := d.undefBit.2.oracle} := by
    simp [e, i4, step, Cpu.stopped, sem3, sem2, sem1, sem0, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, BitVec.add_assoc]
  let sum := Flags.addResult .q (creditSent s) 1200
  have sem5 : f = {e with
      rip := base + 148, regs := {e.regs with rcx := sum},
      flags := Flags.add .q (creditSent s) 1200 e.flags} := by
    simp [f, i5, step, Cpu.stopped, sem4, sem3, sem2, sem1, sem0, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, ones, sum, BitVec.add_assoc]
  let carry := Flags.addCF .q (creditSent s) 1200
  let high := Flags.adcResult .q 0 0 carry
  have sem6 : g = {f with
      rip := base + 152, regs := {f.regs with r10 := high},
      flags := Flags.adc .q 0 0 carry f.flags} := by
    simp [g, i6, step, Cpu.stopped, sem5, sem4, sem3, sem2, sem1, sem0, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, ones, Flags.add, high, carry,
      BitVec.add_assoc]
  let borrow := Flags.subCF .q product.1 sum
  have sem7 : h = {g with rip := base + 155, flags := Flags.sub .q product.1 sum g.flags} := by
    simp [h, i7, step, Cpu.stopped, sem6, sem5, sem4, sem3, sem2, sem1, sem0, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have sem8 : j = {h with
      rip := base + 158, regs := {h.regs with rdx := Flags.sbbResult .q product.2 high borrow},
      flags := Flags.sbb .q product.2 high borrow h.flags} := by
    simp [j, i8, step, Cpu.stopped, sem7, sem6, sem5, sem4, sem3, sem2, sem1, sem0, live,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
      ones, Flags.sub, borrow, BitVec.add_assoc]
  have condition : j.flags.cf = decide (3 * (creditRead s).toNat < (creditSent s).toNat + datagramSize) := by
    rw [sem8]
    exact creditBranch (creditRead s) (creditSent s)
  have fetch0 := fetchOffset base s 116 i0 (by decide) pc img decode0
  have live1 : a.ms = none := by simpa only [sem0] using live
  have pc1 : a.rip = base + 123 := by rw [sem0]
  have img1 : memoryImage base a.mem = image := by simpa only [sem0] using img
  have fetch1 := fetchOffset base a 123 i1 (by decide) pc1 img1 decode1
  have live2 : b.ms = none := by simpa only [sem1, sem0] using live
  have pc2 : b.rip = base + 128 := by rw [sem1]
  have img2 : memoryImage base b.mem = image := by simpa only [sem1, sem0] using img
  have fetch2 := fetchOffset base b 128 i2 (by decide) pc2 img2 decode2
  have live3 : c.ms = none := by simpa only [sem2, sem1, sem0] using live
  have pc3 : c.rip = base + 131 := by rw [sem2]
  have img3 : memoryImage base c.mem = image := by simpa only [sem2, sem1, sem0] using img
  have fetch3 := fetchOffset base c 131 i3 (by decide) pc3 img3 decode3
  have live4 : d.ms = none := by simpa only [sem3, sem2, sem1, sem0] using live
  have pc4 : d.rip = base + 138 := by rw [sem3]
  have img4 : memoryImage base d.mem = image := by simpa only [sem3, sem2, sem1, sem0] using img
  have fetch4 := fetchOffset base d 138 i4 (by decide) pc4 img4 decode4
  have live5 : e.ms = none := by simpa only [sem4, sem3, sem2, sem1, sem0] using live
  have pc5 : e.rip = base + 141 := by rw [sem4]
  have img5 : memoryImage base e.mem = image := by simpa only [sem4, sem3, sem2, sem1, sem0] using img
  have fetch5 := fetchOffset base e 141 i5 (by decide) pc5 img5 decode5
  have live6 : f.ms = none := by simpa only [sem5, sem4, sem3, sem2, sem1, sem0] using live
  have pc6 : f.rip = base + 148 := by rw [sem5]
  have img6 : memoryImage base f.mem = image := by simpa only [sem5, sem4, sem3, sem2, sem1, sem0] using img
  have fetch6 := fetchOffset base f 148 i6 (by decide) pc6 img6 decode6
  have live7 : g.ms = none := by simpa only [sem6, sem5, sem4, sem3, sem2, sem1, sem0] using live
  have pc7 : g.rip = base + 152 := by rw [sem6]
  have img7 : memoryImage base g.mem = image := by simpa only [sem6, sem5, sem4, sem3, sem2, sem1, sem0] using img
  have fetch7 := fetchOffset base g 152 i7 (by decide) pc7 img7 decode7
  have live8 : h.ms = none := by simpa only [sem7, sem6, sem5, sem4, sem3, sem2, sem1, sem0] using live
  have pc8 : h.rip = base + 155 := by rw [sem7]
  have img8 : memoryImage base h.mem = image := by simpa only [sem7, sem6, sem5, sem4, sem3, sem2, sem1, sem0] using img
  have fetch8 := fetchOffset base h 155 i8 (by decide) pc8 img8 decode8
  have live9 : j.ms = none := by simpa only [sem8, sem7, sem6, sem5, sem4, sem3, sem2, sem1, sem0] using live
  have pc9 : j.rip = base + 158 := by rw [sem8]
  have img9 : memoryImage base j.mem = image := by simpa only [sem8, sem7, sem6, sem5, sem4, sem3, sem2, sem1, sem0] using img
  have fetch9 := fetchOffset base j 158 i9 (by decide) pc9 img9 decode9
  let blocked := 3 * (creditRead s).toNat < (creditSent s).toNat + datagramSize
  let t : Cpu := {j with rip := base + (if blocked then 422 else 164)}
  have dest : j.rip + 6#64 + 258#64 = base + 422 := by rw [pc9]; bv_omega
  have fall : j.rip + 6#64 = base + 164 := by rw [pc9]; bv_omega
  have branch : step i9 j = t := by
    by_cases hd : blocked
    · have commitCanonical : canonical (base + 422#64) = true := commit
      have taken : j.flags.cf = true := by simpa [blocked, hd] using condition
      simp [i9, t, hd, step, Cpu.stopped, live9, Op.lockIllegal, Cc.eval, taken, Cpu.setRipChecked, dest, commitCanonical]
    · have skip : j.flags.cf = false := by simpa [blocked, hd] using condition
      simp [i9, t, hd, step, Cpu.stopped, live9, Op.lockIllegal, Cc.eval, skip, Cpu.setRip, fall]
  have run9 : Fetched base j [observe i9 j] t :=
    .next live9 fetch9 (branch.symm ▸ .done t)
  have run8 := Fetched.next live8 fetch8 run9
  have run7 := Fetched.next live7 fetch7 run8
  have run6 := Fetched.next live6 fetch6 run7
  have run5 := Fetched.next live5 fetch5 run6
  have run4 := Fetched.next live4 fetch4 run5
  have run3 := Fetched.next live3 fetch3 run4
  have run2 := Fetched.next live2 fetch2 run3
  have run1 := Fetched.next live1 fetch1 run2
  have run0 := Fetched.next live fetch0 run1
  refine ⟨t, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [creditBodyTrace, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset,
      Regs.get, Cpu.getReg, receiveOffset, transmitOffset, pc, pc1, pc2, pc3, pc4, pc5, pc6, pc7,
      pc8, pc9, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9,
      sem8, sem7, sem6, sem5, sem4, sem3, sem2, sem1, sem0] using run0
  all_goals
    simp [t, sem8, sem7, sem6, sem5, sem4, sem3, sem2, sem1, sem0, live, Quic.PTOPeriod.X86_64.ambient,
      Flags.sbb, Flags.sub, Flags.adc, Flags.add, Flags.logic, Flags.mulFlags, Flags.fromResult]

end Quic.SetLossTimer.RFC9002.X86_64
