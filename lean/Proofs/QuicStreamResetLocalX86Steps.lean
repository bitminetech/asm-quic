import Proofs.QuicStreamResetLocalX86Fetch
import Proofs.QuicHeapFreeX86Effect

namespace Quic.StreamResetLocal.X86_64

open X86 Quic.Baseline Quic.StreamResetLocal.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 4 (write (cmp s .q s.regs.rsp 8) .rsp (s.regs.rsp - 8))
  | 4 => atPC base 7 (write s .rcx (s.mem.readSize .q s.regs.rsi))
  | 7 => atPC base 10 (write (sum s s.regs.rcx s.regs.rdi) .rcx (s.regs.rcx + s.regs.rdi))
  | 10 => atPC base 13 (write s .rax (s.mem.readSize .q s.regs.rdx))
  | 13 => atPC base 17 (store s .q (s.regs.rcx + 64) s.regs.rax)
  | 17 => atPC base 21 (write s .rax (s.mem.readSize .q (s.regs.rcx + 48)))
  | 21 => atPC base 27 (logic s .q (s.regs.rax &&& 2048))
  | 27 => atPC base (if s.flags.zf then 29 else 62) s
  | 29 => atPC base 35 (write (logic s .q (s.regs.rax ||| 18944)) .rax (s.regs.rax ||| 18944))
  | 35 => atPC base 41 (logic s .q (s.regs.rax &&& 256))
  | 41 => atPC base (if s.flags.zf then 43 else 49) s
  | 43 => atPC base 49 (write (logic s .q (s.regs.rax ||| 1280)) .rax (s.regs.rax ||| 1280))
  | 49 => atPC base 53 (write (logic s .q (s.regs.rax &&& (-13))) .rax (s.regs.rax &&& (-13)))
  | 53 => atPC base 57 (store s .q (s.regs.rcx + 48) s.regs.rax)
  | 57 => {s with regs := s.regs.set .rsp (s.regs.rsp - 8),
                   rip := base + 96,
                   mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 62)}
  | 62 => atPC base 64 (write (logic s .d 0) .rax 0)
  | 64 => atPC base 68 (write (sum s s.regs.rsp 8) .rsp (s.regs.rsp + 8))
  | 68 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 4 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
  | 7 => ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩
  | 10 => ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩
  | 13 => ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .rax), 4⟩
  | 17 => ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 48}), 4⟩
  | 21 => ⟨.bin .test .q (.reg .rax) (.imm 2048), 6⟩
  | 27 => ⟨.jcc .ne 33, 2⟩
  | 29 => ⟨.bin .or .q (.reg .rax) (.imm 18944), 6⟩
  | 35 => ⟨.bin .test .q (.reg .rax) (.imm 256), 6⟩
  | 41 => ⟨.jcc .ne 6, 2⟩
  | 43 => ⟨.bin .or .q (.reg .rax) (.imm 1280), 6⟩
  | 49 => ⟨.bin .and .q (.reg .rax) (.imm (-13)), 4⟩
  | 53 => ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rax), 4⟩
  | 57 => ⟨.call (.rel 34), 5⟩
  | 62 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 64 => ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 68 => ⟨.ret, 1⟩
  | _ => ⟨.ret, 1⟩

theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 57 → canonical (base + 96) = true)
    (returning : off = 68 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c62 := code 62 (by decide)
  have c49 := code 49 (by decide)
  have branchAddr : Quic.HeapFree.X86_64.addr base 27 + 35#64 =
      Quic.HeapFree.X86_64.addr base 62 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  have jumpAddr : Quic.HeapFree.X86_64.addr base 41 + 8#64 =
      Quic.HeapFree.X86_64.addr base 49 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  have callAddr : Quic.HeapFree.X86_64.addr base 57 + 39#64 =
      base + 96 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  change canonical (Quic.HeapFree.X86_64.addr base 62) = true at c62
  change canonical (Quic.HeapFree.X86_64.addr base 49) = true at c49
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      Flags.addResult, Flags.subResult, pc, addr, c49, c62, call, returning,
      allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp_all [branchAddr, jumpAddr, callAddr])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [branchAddr, jumpAddr, callAddr, c49, c62] at *)
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (have h := call trivial; simp [h])
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)
theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 57 → canonical (base + 96) = true)
    (returning : off = 68 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code call returning) tail

end Quic.StreamResetLocal.X86_64
