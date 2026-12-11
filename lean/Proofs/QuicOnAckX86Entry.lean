import Expected.QuicOnAckX86Entry
import Std.Tactic.BVDecide

namespace Quic.OnAck.X86_64

open X86
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem fetchAt (base : Val) (s : Cpu) (off : Nat) (valid : off < 2^64)
    (location : s.rip = base + BitVec.ofNat 64 off) (loaded : memoryImage base s.mem = image)
    (i : Instr) (code : decode (image.drop off) = some i) : fetch base s = some i := by
  unfold fetch
  rw [loaded, location]
  have cancel : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt valid]

private theorem one (base : Val) (s v t : Cpu) (i : Instr) (alive : s.ms = none)
    (decoded : fetch base s = some i) (executed : step i s = v) {events : List Event}
    (rest : Fetched base v events t) : Fetched base s (observe i s :: events) t :=
  Fetched.next alive decoded (executed.symm ▸ rest)

private theorem mask64 (x : Val) : x &&& 18446744073709551615#64 = x := by bv_decide

theorem fetched_entry : EntryExpected := by
  intro base s alive pc loaded
  let offset := s.mem.readSize .q s.regs.rsi
  let a : Cpu := {s with rip := base + 17, regs := {s.regs with r15 := s.regs.rdi}}
  let b : Cpu := {a with rip := base + 20, regs := {a.regs with rbx := offset}}
  let c : Cpu := {b with
    rip := base + 23
    regs := {b.regs with rbx := offset + s.regs.rdi}
    flags := Flags.add .q offset s.regs.rdi b.flags}
  let d : Cpu := {c with rip := base + 27, regs := {c.regs with rbp := s.mem.readSize .q (s.regs.rsi + 8)}}
  let e : Cpu := {d with rip := base + 30, regs := {d.regs with r12 := s.regs.rdx}}
  let f : Cpu := {e with rip := base + 34, regs := {e.regs with r13 := s.mem.readSize .q (s.regs.rsi + 16)}}
  let t : Cpu := {f with rip := base + 38, regs := {f.regs with rcx := s.mem.readSize .q (s.regs.rsi + 24)}}
  let i₀ : Instr := ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  let i₁ : Instr := ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  let i₂ : Instr := ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  let i₃ : Instr := ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
  let i₄ : Instr := ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  let i₅ : Instr := ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩
  let i₆ : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩
  have sa : step i₀ s = a := by
    simp [i₀, a, pc, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, BitVec.add_assoc]
  have sb : step i₁ a = b := by
    simp [i₁, b, a, offset, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get,
      Regs.set, Value.writeView, Ea.addr, Ea.offset, BitVec.add_assoc]
  have sc : step i₂ b = c := by
    simp [i₂, c, b, a, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get,
      Regs.set, Value.trunc, Value.writeView, Size.mask, mask64, Flags.addResult, BitVec.add_assoc]
  have sd : step i₃ c = d := by
    simp [i₃, d, c, b, a, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get,
      Regs.set, Value.writeView, Ea.addr, Ea.offset, BitVec.add_assoc]
  have se : step i₄ d = e := by
    simp [i₄, e, d, c, b, a, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, BitVec.add_assoc]
  have sf : step i₅ e = f := by
    simp [i₅, f, e, d, c, b, a, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get,
      Regs.set, Value.writeView, Ea.addr, Ea.offset, BitVec.add_assoc]
  have st : step i₆ f = t := by
    simp [i₆, t, f, e, d, c, b, a, step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get,
      Regs.set, Value.writeView, Ea.addr, Ea.offset, BitVec.add_assoc]
  have run := one base s a t i₀ alive (fetchAt base s 14 (by decide) pc loaded i₀ (by decide)) sa <|
    one base a b t i₁ alive (fetchAt base a 17 (by decide) rfl loaded i₁ (by decide)) sb <|
    one base b c t i₂ alive (fetchAt base b 20 (by decide) rfl loaded i₂ (by decide)) sc <|
    one base c d t i₃ alive (fetchAt base c 23 (by decide) rfl loaded i₃ (by decide)) sd <|
    one base d e t i₄ alive (fetchAt base d 27 (by decide) rfl loaded i₄ (by decide)) se <|
    one base e f t i₅ alive (fetchAt base e 30 (by decide) rfl loaded i₅ (by decide)) sf <|
    one base f t t i₆ alive (fetchAt base f 34 (by decide) rfl loaded i₆ (by decide)) st (.done t)
  refine ⟨t, _, run, rfl, alive, rfl, rfl, ?_⟩
  simp [observe, i₀, i₁, i₂, i₃, i₄, i₅, i₆, a, b, c, d, e, f, pc,
    Ea.addr, Ea.offset, Regs.get]

end Quic.OnAck.X86_64
