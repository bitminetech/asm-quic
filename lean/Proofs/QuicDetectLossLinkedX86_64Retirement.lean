import Proofs.QuicDetectLossLinkedX86_64Scan
import Proofs.QuicDetectLossArithmetic

namespace Quic.DetectLoss.X86_64.Linked

open X86
open Expected (MachineEvent Word)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- Execute the portable retirement-request setup and the exact linked call.
The request occupies the dead lookup words plus their adjacent scratch word. -/
theorem retire_lost_call (base : Word) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 590)
    (loaded : memoryImage base s.mem = LinkedArtifact.x86Image)
    (targetCanonical : canonical (base - 2256) = true)
    (requestApart : ∀ index : Nat, index ∈ [32, 40, 48] →
      ImageApart base (s.regs.rsp + BitVec.ofNat 64 index) 8)
    (returnApart : ImageApart base (s.regs.rsp - 8) 8) :
    let stack := s.regs.rsp
    let conn := s.regs.rbx - s.regs.r15
    let slot := s.regs.rax - s.regs.r15
    let m := ((s.mem.writeSize .q (stack + 32) conn).writeSize .q (stack + 40) slot).writeSize .q (stack + 48) 0
    ∃ t, Fetched base s
      [.fetch (base + 590) 3, .fetch (base + 593) 3, .fetch (base + 596) 3,
        .fetch (base + 599) 5, .write (stack + 32) 8, .fetch (base + 604) 5, .write (stack + 40) 8,
        .fetch (base + 609) 9, .write (stack + 48) 8, .fetch (base + 618) 3,
        .fetch (base + 621) 5, .fetch (base + 626) 5, .write (stack - 8) 8] t ∧
      t.rip = base - 2256 ∧ t.ms = none ∧
      t.regs = { s.regs with rcx := conn, rax := slot, rdi := s.regs.r15, rsi := stack + 32, rsp := stack - 8 } ∧
      t.mem = m.writeSize .q (stack - 8) (base + 631) ∧
      memoryImage base t.mem = LinkedArtifact.x86Image := by
  let stack := s.regs.rsp
  let conn := s.regs.rbx - s.regs.r15
  let slot := s.regs.rax - s.regs.r15
  let a : Cpu := { s with rip := base + 593, regs := { s.regs with rcx := s.regs.rbx } }
  let b : Cpu := { a with
    rip := base + 596
    regs := { a.regs with rcx := conn }
    flags := Flags.sub .q a.regs.rcx a.regs.r15 a.flags }
  let c : Cpu := { b with
    rip := base + 599
    regs := { b.regs with rax := slot }
    flags := Flags.sub .q b.regs.rax b.regs.r15 b.flags }
  let d : Cpu := { c with rip := base + 604, mem := c.mem.writeSize .q (stack + 32) conn }
  let e : Cpu := { d with rip := base + 609, mem := d.mem.writeSize .q (stack + 40) slot }
  let f : Cpu := { e with rip := base + 618, mem := e.mem.writeSize .q (stack + 48) 0 }
  let g : Cpu := { f with rip := base + 621, regs := { f.regs with rdi := s.regs.r15 } }
  let h : Cpu := { g with rip := base + 626, regs := { g.regs with rsi := stack + 32 } }
  let t : Cpu := { h with
    rip := base - 2256
    regs := { h.regs with rsp := stack - 8 }
    mem := h.mem.writeSize .q (stack - 8) (base + 631) }
  let i0 : Instr := ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩
  let i1 : Instr := ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩
  let i2 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  let i3 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rcx), 5⟩
  let i4 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 40 }) (.reg .rax), 5⟩
  let i5 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 48 }) (.imm 0), 9⟩
  let i6 : Instr := ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  let i7 : Instr := ⟨.lea .q .rsi { base := some .rsp, disp := 32 }, 5⟩
  let i8 : Instr := ⟨.call (.rel (-2887)), 5⟩
  have loadD : memoryImage base d.mem = LinkedArtifact.x86Image :=
    write64_preserves_image base c.mem (stack + 32) conn loaded (requestApart 32 (by decide))
  have loadE : memoryImage base e.mem = LinkedArtifact.x86Image :=
    write64_preserves_image base d.mem (stack + 40) slot loadD (requestApart 40 (by decide))
  have loadF : memoryImage base f.mem = LinkedArtifact.x86Image :=
    write64_preserves_image base e.mem (stack + 48) 0 loadE (requestApart 48 (by decide))
  have loadT : memoryImage base t.mem = LinkedArtifact.x86Image :=
    write64_preserves_image base h.mem (stack - 8) (base + 631) loadF returnApart
  have k0 := fetchAt base s 590 i0 (by decide) pc loaded (by decide +kernel)
  have k1 := fetchAt base a 593 i1 (by decide) rfl loaded (by decide +kernel)
  have k2 := fetchAt base b 596 i2 (by decide) rfl loaded (by decide +kernel)
  have k3 := fetchAt base c 599 i3 (by decide) rfl loaded (by decide +kernel)
  have k4 := fetchAt base d 604 i4 (by decide) rfl loadD (by decide +kernel)
  have k5 := fetchAt base e 609 i5 (by decide) rfl loadE (by decide +kernel)
  have k6 := fetchAt base f 618 i6 (by decide) rfl loadF (by decide +kernel)
  have k7 := fetchAt base g 621 i7 (by decide) rfl loadF (by decide +kernel)
  have k8 := fetchAt base h 626 i8 (by decide) rfl loadF (by decide +kernel)
  have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have e0 : step i0 s = a := by
    simp [i0, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.set, Value.writeView, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have e1 : step i1 a = b := by
    simp [i1, a, b, conn, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.set, Value.writeView, Value.trunc, Size.mask, Flags.subResult, ones, BitVec.add_assoc]
  have e2 : step i2 b = c := by
    simp [i2, a, b, c, slot, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.set, Value.writeView, Value.trunc, Size.mask, Flags.subResult, ones, BitVec.add_assoc]
  have e3 : step i3 c = d := by
    simp [i3, a, b, c, d, stack, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have e4 : step i4 d = e := by
    simp [i4, a, b, c, d, e, stack, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have e5 : step i5 e = f := by
    simp [i5, a, b, c, d, e, f, stack, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have e6 : step i6 f = g := by
    simp [i6, a, b, c, d, e, f, g, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.set, Value.writeView, Value.trunc, Size.mask, ones, BitVec.add_assoc]
  have e7 : step i7 g = h := by
    simp [i7, a, b, c, d, e, f, g, h, stack, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get, Regs.set, Value.writeView, Value.trunc,
      Size.mask, ones, BitVec.add_assoc]
  have e8 : step i8 h = t := by
    have hLive : h.ms = none := live
    have after : h.rip + 5#64 = base + 631#64 := by change base + 626 + 5 = _; bv_omega
    have dest : base + 631#64 + (-2887 : Word) = base - 2256 := by bv_omega
    simp [i8, step, Cpu.stopped, hLive, Op.lockIllegal]
    rw [after, show base + 631#64 + 18446744073709548729#64 = _ from dest,
      if_pos targetCanonical]
    simp [t, h, g, f, e, d, c, b, a, stack, Cpu.push, Cpu.setReg, Cpu.getReg, Cpu.writeMem, Cpu.setRip,
      Size.bytes, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, ones]
  refine ⟨t, ?_, rfl, live, rfl, rfl, loadT⟩
  have o0 : X86_64.observe s i0 = [.fetch (base + 590) 3] := by simp [X86_64.observe, i0, pc]
  have o1 : X86_64.observe a i1 = [.fetch (base + 593) 3] := rfl
  have o2 : X86_64.observe b i2 = [.fetch (base + 596) 3] := rfl
  have o3 : X86_64.observe c i3 = [.fetch (base + 599) 5, .write (stack + 32) 8] := by
    simp [X86_64.observe, i3, a, b, c, stack, Ea.addr, Ea.offset, Regs.get]
  have o4 : X86_64.observe d i4 = [.fetch (base + 604) 5, .write (stack + 40) 8] := by
    simp [X86_64.observe, i4, a, b, c, d, stack, Ea.addr, Ea.offset, Regs.get]
  have o5 : X86_64.observe e i5 = [.fetch (base + 609) 9, .write (stack + 48) 8] := by
    simp [X86_64.observe, i5, a, b, c, d, e, stack, Ea.addr, Ea.offset, Regs.get]
  have o6 : X86_64.observe f i6 = [.fetch (base + 618) 3] := rfl
  have o7 : X86_64.observe g i7 = [.fetch (base + 621) 5] := rfl
  have o8 : X86_64.observe h i8 = [.fetch (base + 626) 5, .write (stack - 8) 8] := rfl
  have lift {p q : Cpu} {j : Instr} {head tail : List MachineEvent}
      (running : p.ms = none) (read : fetch base p = some j) (next : step j p = q)
      (headEq : X86_64.observe p j = head) (rest : Fetched base q tail t) :
      Fetched base p (head ++ tail) t := by
    rw [← headEq]
    exact .next running read (by rw [next]; exact rest)
  have r8 : Fetched base h
      ([.fetch (base + 626) 5, .write (stack - 8) 8] ++ _) t :=
    lift live k8 e8 o8 (.done t)
  have r7 : Fetched base g
      ([.fetch (base + 621) 5] ++ _) t :=
    lift live k7 e7 o7 r8
  have r6 : Fetched base f
      ([.fetch (base + 618) 3] ++ _) t :=
    lift live k6 e6 o6 r7
  have r5 : Fetched base e
      ([.fetch (base + 609) 9, .write (stack + 48) 8] ++ _) t :=
    lift live k5 e5 o5 r6
  have r4 : Fetched base d
      ([.fetch (base + 604) 5, .write (stack + 40) 8] ++ _) t :=
    lift live k4 e4 o4 r5
  have r3 : Fetched base c
      ([.fetch (base + 599) 5, .write (stack + 32) 8] ++ _) t :=
    lift live k3 e3 o3 r4
  have r2 : Fetched base b
      ([.fetch (base + 596) 3] ++ _) t :=
    lift live k2 e2 o2 r3
  have r1 : Fetched base a
      ([.fetch (base + 593) 3] ++ _) t :=
    lift live k1 e1 o1 r2
  have r0 : Fetched base s
      ([.fetch (base + 590) 3] ++ _) t :=
    lift live k0 e0 o0 r1
  exact r0

end Quic.DetectLoss.X86_64.Linked
