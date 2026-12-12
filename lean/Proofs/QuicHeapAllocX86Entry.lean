import Proofs.QuicHeapAllocX86Fetch

namespace Quic.HeapAlloc.X86_64
open X86 Registered
open Quic.Put24.Contract (Load Profile)

theorem addr_add (base : Val) (a b : Nat) :
    addr base a + BitVec.ofNat 64 b = addr base (a+b) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

def move (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false

theorem effect0 (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 952 }), 7⟩ s =
      move s .r8 (s.mem.readSize .q (s.regs.rdi + 952)) (s.rip + 7) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Value.writeView, Size.mask, allOnes]

theorem effect7 (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩ s =
      move s .rsi (s.mem.readSize .q s.regs.rsi) (s.rip + 3) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Value.writeView, Size.mask, allOnes]

theorem effect10 (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rax { base := some .r8, disp := -16 }, 4⟩ s =
      move s .rax (s.regs.r8 - 16) (s.rip + 4) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Value.writeView,
    Size.mask, allOnes, BitVec.sub_eq_add_neg]

def entryPrefix (base : Val) (s : Cpu) : Cpu :=
  move (move (move s .r8 (s.mem.readSize .q (s.regs.rdi + 952)) (addr base 7))
    .rsi (s.mem.readSize .q s.regs.rsi) (addr base 10))
    .rax (s.mem.readSize .q (s.regs.rdi + 952) - 16) (addr base 14)

theorem entry_prefix {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    Steps p.entry
      [⟨addr p.entry 0, 7, some (.read, p.state + 952, 8)⟩,
       ⟨addr p.entry 7, 3, some (.read, p.requested, 8)⟩, ⟨addr p.entry 10, 4, none⟩]
      a.initial (entryPrefix p.entry a.initial) := by
  dsimp only
  let base := load.actualEntry
  let s := a.initial
  let x := move s .r8 (s.mem.readSize .q (s.regs.rdi + 952)) (addr base 7)
  let y := move x .rsi (s.mem.readSize .q s.regs.rsi) (addr base 10)
  change Steps base (observe base 0 s :: observe base 7 x :: observe base 10 y :: []) s _
  refine nextAt (off := 0) (i := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 952}), 7⟩)
    (by decide) e.image e.live (by simpa [addr] using e.pc) (by decide) (by decide +kernel) (u := x) ?_ ?_
  · rw [effect0 _ e.live, e.pc]
    rfl
  refine nextAt (off := 7) (i := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩)
    (by decide) e.image e.live rfl (by decide) (by decide +kernel) (u := y) ?_ ?_
  · rw [effect7 x e.live]
    exact congrArg (move x .rsi (s.mem.readSize .q s.regs.rsi)) (addr_add base 7 3)
  refine nextAt (off := 10) (i := ⟨.lea .q .rax {base := some .r8, disp := -16}, 4⟩)
    (by decide) e.image e.live rfl (by decide) (by decide +kernel) (u := entryPrefix base s) ?_ (.nil _)
  rw [effect10 y e.live]
  exact congrArg (move y .rax (s.mem.readSize .q (s.regs.rdi + 952) - 16)) (addr_add base 10 4)

end Quic.HeapAlloc.X86_64
