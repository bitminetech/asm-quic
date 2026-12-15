import Proofs.QuicStreamDropX86Fetch
import Proofs.QuicHeapFreeX86Effect

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 4 (write (cmp s .q s.regs.rsp 24) .rsp (s.regs.rsp - 24))
  | 4 => atPC base 7 (write s .rax (s.mem.readSize .q s.regs.rsi))
  | 7 => atPC base 10 (write (sum s s.regs.rax s.regs.rdi) .rax (s.regs.rax + s.regs.rdi))
  | 10 => atPC base 14 (store s .q s.regs.rsp s.regs.rdi)
  | 14 => atPC base 19 (store s .q (s.regs.rsp + 8) s.regs.rax)
  | 19 => atPC base 24 (write s .rcx (s.mem.readSize .q (s.regs.rsp + 8)))
  | 24 => atPC base 28 (write s .rdx (s.mem.readSize .q (s.regs.rcx + 72)))
  | 28 => atPC base 31 (logic s .q s.regs.rdx)
  | 31 => atPC base (if s.flags.zf then 62 else 33) s
  | 33 => atPC base 37 (write s .rdi (s.mem.readSize .q s.regs.rsp))
  | 37 => atPC base 41 (write s .rax (s.mem.readSize .q (s.regs.rdi + s.regs.rdx)))
  | 41 => atPC base 45 (store s .q (s.regs.rcx + 72) s.regs.rax)
  | 45 => atPC base 50 (store s .q (s.regs.rsp + 16) s.regs.rdx)
  | 50 => atPC base 55 (write s .rsi (s.regs.rsp + 16))
  | 55 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 60 - 48140
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 60) }
  | 60 => atPC base 19 s
  | 62 => atPC base 70 (store s .q (s.regs.rcx + 80) 0)
  | 70 => atPC base 81 (store s .q (s.regs.rcx + 128) 0)
  | 81 => atPC base 89 (logic s .q (s.mem.readSize .q (s.regs.rcx + 48) &&& 256))
  | 89 => atPC base (if s.flags.zf then 113 else 91) s
  | 91 => atPC base 95 (write s .rdi (s.mem.readSize .q s.regs.rsp))
  | 95 => atPC base 98 (write (cmp s .q s.regs.rcx s.regs.rdi) .rcx (s.regs.rcx - s.regs.rdi))
  | 98 => atPC base 103 (store s .q (s.regs.rsp + 16) s.regs.rcx)
  | 103 => atPC base 108 (write s .rsi (s.regs.rsp + 16))
  | 108 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 128
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 113) }
  | 113 => atPC base 115 (write (logic s .d 0) .rax 0)
  | 115 => atPC base 119 (write (sum s s.regs.rsp 24) .rsp (s.regs.rsp + 24))
  | 119 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
  | 4 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 7 => ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
  | 10 => ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | 14 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | 19 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 24 => ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 72}), 4⟩
  | 28 => ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 31 => ⟨.jcc .e 29, 2⟩
  | 33 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | 37 => ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx}), 4⟩
  | 41 => ⟨.mov .q (.mem {base := some .rcx, disp := 72}) (.reg .rax), 4⟩
  | 45 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | 50 => ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | 55 => ⟨.call (.rel (-48140)), 5⟩
  | 60 => ⟨.jmp (.rel (-43)), 2⟩
  | 62 => ⟨.mov .q (.mem {base := some .rcx, disp := 80}) (.imm 0), 8⟩
  | 70 => ⟨.mov .q (.mem {base := some .rcx, disp := 128}) (.imm 0), 11⟩
  | 81 => ⟨.bin .test .q (.mem {base := some .rcx, disp := 48}) (.imm 256), 8⟩
  | 89 => ⟨.jcc .e 22, 2⟩
  | 91 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | 95 => ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
  | 98 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩
  | 103 => ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | 108 => ⟨.call (.rel 15), 5⟩
  | 113 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 115 => ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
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
    (call : off = 55 → canonical (base + 60 - 48140) = true)
    (receive : off = 108 → canonical (base + 128) = true)
    (returning : off = 119 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c113 := code 113 (by decide)
  have c62 := code 62 (by decide)
  have c19 := code 19 (by decide)
  have rxBranch : Quic.HeapFree.X86_64.addr base 89 + 24#64 =
      Quic.HeapFree.X86_64.addr base 113 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  have rxAt : Quic.HeapFree.X86_64.addr base 113 + 15#64 = base + 128 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have rxCall : Quic.HeapFree.X86_64.addr base 108 + 20#64 = base + 128 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have rxReturn : Quic.HeapFree.X86_64.addr base 108 + 5#64 =
      Quic.HeapFree.X86_64.addr base 113 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  change canonical (Quic.HeapFree.X86_64.addr base 113) = true at c113
  have branchAddr : Quic.HeapFree.X86_64.addr base 31 + 31#64 =
      Quic.HeapFree.X86_64.addr base 62 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  have jumpAddr : Quic.HeapFree.X86_64.addr base 60 + 18446744073709551575#64 =
      Quic.HeapFree.X86_64.addr base 19 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  have callAddr : Quic.HeapFree.X86_64.addr base 55 + 18446744073709503481#64 =
      base + 60#64 - 48140#64 := by unfold Quic.HeapFree.X86_64.addr; bv_omega
  change canonical (Quic.HeapFree.X86_64.addr base 62) = true at c62
  change canonical (Quic.HeapFree.X86_64.addr base 19) = true at c19
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      Flags.addResult, Flags.subResult, pc, addr, c19, c62, c113, call, receive, returning,
      rxBranch, rxAt, rxCall, rxReturn, allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp_all [branchAddr, jumpAddr, callAddr])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [branchAddr, jumpAddr, callAddr, c19, c62] at *)
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (have h := receive trivial; simp [h])
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)
  all_goals intro bad
  all_goals have good : canonical (base + 128) = true := receive (by decide)
  all_goals exact False.elim (Bool.noConfusion (bad.symm.trans good))

theorem scalarStep {base callee : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 55 → canonical (base + 60 - 48140) = true)
    (returning : off = 119 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base callee events (scalar base s off) t)
    (receive : off = 108 → canonical (base + 128) = true := by intro h; contradiction) :
    Steps base callee (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code call receive returning) tail

end Quic.StreamDrop.X86_64
