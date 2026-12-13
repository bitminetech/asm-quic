import Proofs.QuicStreamDropRxX86Fetch
import Proofs.QuicHeapFreeX86Effect

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 4 (write (cmp s .q s.regs.rsp 24) .rsp (s.regs.rsp - 24))
  | 4 => atPC base 7 (write s .rax (s.mem.readSize .q s.regs.rsi))
  | 7 => atPC base 10 (write (sum s s.regs.rax s.regs.rdi) .rax (s.regs.rax + s.regs.rdi))
  | 10 => atPC base 14 (store s .q s.regs.rsp s.regs.rdi)
  | 14 => atPC base 19 (store s .q (s.regs.rsp + 8) s.regs.rax)
  | 19 => atPC base 24 (write s .rcx (s.mem.readSize .q (s.regs.rsp + 8)))
  | 24 => atPC base 31 (write s .rdx (s.mem.readSize .q (s.regs.rcx + 304)))
  | 31 => atPC base 34 (logic s .q s.regs.rdx)
  | 34 => atPC base (if s.flags.zf then 68 else 36) s
  | 36 => atPC base 40 (write s .rdi (s.mem.readSize .q s.regs.rsp))
  | 40 => atPC base 44 (write s .rax (s.mem.readSize .q (s.regs.rdi + s.regs.rdx)))
  | 44 => atPC base 51 (store s .q (s.regs.rcx + 304) s.regs.rax)
  | 51 => atPC base 56 (store s .q (s.regs.rsp + 16) s.regs.rdx)
  | 56 => atPC base 61 (write s .rsi (s.regs.rsp + 16))
  | 61 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 66 - 47090
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 66) }
  | 66 => atPC base 19 s
  | 68 => atPC base 70 (write (logic s .d 0) .rax 0)
  | 70 => atPC base 74 (write (sum s s.regs.rsp 24) .rsp (s.regs.rsp + 24))
  | 74 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
  | 4 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 7 => ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
  | 10 => ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | 14 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | 19 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 24 => ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 304}), 7⟩
  | 31 => ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 34 => ⟨.jcc .e 32, 2⟩
  | 36 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | 40 => ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx}), 4⟩
  | 44 => ⟨.mov .q (.mem {base := some .rcx, disp := 304}) (.reg .rax), 7⟩
  | 51 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | 56 => ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | 61 => ⟨.call (.rel (-47090)), 5⟩
  | 66 => ⟨.jmp (.rel (-49)), 2⟩
  | 68 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 70 => ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
  | _ => ⟨.ret, 1⟩

theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 61 → canonical (base + 66 - 47090) = true)
    (returning : off = 74 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c68 := code 68 (by decide)
  have c19 := code 19 (by decide)
  have branchAddr : Quic.HeapFree.X86_64.addr base 34 + 34#64 =
      Quic.HeapFree.X86_64.addr base 68 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  have jumpAddr : Quic.HeapFree.X86_64.addr base 66 + 18446744073709551569#64 =
      Quic.HeapFree.X86_64.addr base 19 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  have callAddr : Quic.HeapFree.X86_64.addr base 61 + 18446744073709504531#64 =
      base + 66#64 - 47090#64 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  change canonical (Quic.HeapFree.X86_64.addr base 68) = true at c68
  change canonical (Quic.HeapFree.X86_64.addr base 19) = true at c19
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      Flags.addResult, Flags.subResult, pc, addr, c19, c68, call, returning,
      allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp_all [branchAddr, jumpAddr, callAddr])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [branchAddr, jumpAddr, callAddr, c19, c68] at *)
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  congr 1
  unfold Quic.HeapFree.X86_64.addr
  bv_omega

theorem scalarStep {base callee : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 61 → canonical (base + 66 - 47090) = true)
    (returning : off = 74 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base callee events (scalar base s off) t) :
    Steps base callee (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code call returning) tail

end Quic.StreamDropRx.X86_64
