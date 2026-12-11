import Expected.QuicTPIntX86_64CopySetup

namespace Quic.TPInt.X86_64

open X86

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private theorem stageValues (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have := i.isLt
  rcases i with ⟨n,h⟩
  simp only [Fin.ext_iff] at *
  omega

private theorem advance (base : Val) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem load (s : Cpu) (g : GPR) (offset : Val) (live : s.ms = none) :
    step ⟨.mov .q (.reg g) (.mem {base := some .rsp, disp := offset}), 5⟩ s =
      (s.setReg .q g (s.mem.readSize .q (s.regs.rsp+offset))).setRip (s.rip+5) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

theorem copy_setup_equal : CopySetupExpected := by
  intro base stage s pc live image success canon
  let off := writerSetupOffset stage
  let a := (s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setRip (address base (off+41))
  let b := a.setRip (address base (off+45))
  let c := {b with regs := {b.regs with rdi := s.mem.readSize .q (s.regs.rsp+96)}, rip := address base (off+50)}
  let d := {c with regs := {c.regs with rsi := s.regs.rsp+88}, rip := address base (off+55)}
  let e := {d with regs := {d.regs with rdx := s.mem.readSize .q (s.regs.rsp+80)}, rip := address base (off+60)}
  let t := {e with regs := {e.regs with rcx := s.mem.readSize .q (s.regs.rsp+80)}, rip := address base (off+63)}
  have ex0 : step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ s = a := by
    have nextPC : s.rip + 2#64 = address base (off+41) := by rw [pc,advance]
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Regs.get, success, Value.trunc, nextPC, a]
  have ex1 : step ⟨.jcc .e 2, 2⟩ a = b := by
    have limb : (a.rip+2#64)+2#64 = address base (off+45) := by
      change (address base (off+41)+2#64)+2#64 = _
      rw [advance,advance]
    have zf : a.flags.zf = true := by
      simp [a, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc]
    have aLive : a.ms = none := live
    have canonicalTarget : canonical (address base (off+45)) = true := canon
    simp [step, Cpu.stopped, aLive, Cc.eval, zf, limb, Cpu.setRipChecked, Cpu.setRip, canonicalTarget, b]
  have ex2 : step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 96}), 5⟩ b = c := by
    rw [load b .rdi 96 live]
    change {b with
      regs := {b.regs with rdi := s.mem.readSize .q (s.regs.rsp+96)}
      rip := address base (off+45) + BitVec.ofNat 64 5} = c
    rw [advance]
  have ex3 : step ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ c = d := by
    have cLive : c.ms = none := live
    have pc' : c.rip + 5#64 = address base (off+55) := advance base (off+50) 5
    simp [step, Cpu.stopped, cLive, Ea.offset, Regs.get, Regs.set, Cpu.setReg, Cpu.setRip,
      Value.writeView, pc', d]
    rfl
  have ex4 : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}), 5⟩ d = e := by
    rw [load d .rdx 80 live]
    change {d with
      regs := {d.regs with rdx := s.mem.readSize .q (s.regs.rsp+80)}
      rip := address base (off+55) + BitVec.ofNat 64 5} = e
    rw [advance]
  have ex5 : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ e = t := by
    have eLive : e.ms = none := live
    have pc' : e.rip + 3#64 = address base (off+63) := advance base (off+60) 3
    have read : e.getReg .q .rdx = s.mem.readSize .q (s.regs.rsp+80) := BitVec.and_allOnes
    simp [step, Cpu.stopped, eLive, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Value.writeView, Regs.set, Op.lockIllegal, read, pc', t]
  have next (u v : Cpu) (i : Instr) (n : Nat) (trace : List Val) (small : n ≤ 60)
      (on : u.ms = none) (site : u.rip = address base (off+n)) (body : memoryImage base u.mem = bytes)
      (decoded : ∀ j : Fin 3, decode (bytes.drop (writerSetupOffset j+n)) = some (.instruction i))
      (effect : step i u = v) (tail : Fetched base v trace t) : Fetched base u (address base (off+n) :: trace) t := by
    rw [← site]
    refine .next on ?_ (effect.symm ▸ tail)
    unfold fetch
    have diff : address base (off+n) - base = BitVec.ofNat 64 (off+n) := by unfold address; bv_omega
    have bound : off+n < 2^64 := by
      unfold off writerSetupOffset
      have := stage.isLt
      split <;> omega
    rw [body, site, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    exact decoded stage
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl⟩
  exact
    next s a ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ 39 _ (by decide) live pc image
      (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex0 <|
    next a b ⟨.jcc .e 2, 2⟩ 41 _ (by decide) live rfl image
      (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex1 <|
    next b c ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 96}), 5⟩ 45 _ (by decide) live rfl image
      (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex2 <|
    next c d ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ 50 _ (by decide) live rfl image
      (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex3 <|
    next d e ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 80}), 5⟩ 55 _ (by decide) live rfl image
      (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex4 <|
    next e t ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ 60 _ (by decide) live rfl image
      (by intro j; rcases stageValues j with rfl | rfl | rfl <;> decide +kernel) ex5 (.done t)

end Quic.TPInt.X86_64
