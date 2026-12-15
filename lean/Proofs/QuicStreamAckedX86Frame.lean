import Proofs.QuicStreamAckedX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.StreamAcked.X86_64

open X86 Quic.Baseline Quic.StreamAcked.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp)
  | 2 => atPC base 4 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r12)
  | 4 => atPC base 6 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r13)
  | 6 => atPC base 10 (write (cmp s .q s.regs.rsp 40) .rsp (s.regs.rsp - 40))
  | 10 => atPC base 15 (store s .q (s.regs.rsp + 32) s.regs.rdi)
  | 15 => atPC base 18 (write s .rax (s.mem.readSize .q (s.regs.rsi)))
  | 18 => atPC base 23 (store s .q (s.regs.rsp + 24) s.regs.rax)
  | 23 => atPC base 27 (write s .rbp (s.regs.rdi + s.regs.rax))
  | 27 => atPC base 31 (write s .r12 (s.mem.readSize .q (s.regs.rsi + 8)))
  | 31 => atPC base 35 (write s .r13 (s.mem.readSize .q (s.regs.rsi + 16)))
  | 35 => atPC base 38 (write (sum s s.regs.r13 s.regs.r12) .r13 (s.regs.r13 + s.regs.r12))
  | 38 => atPC base 42 (logic s .b ((s.mem.readSize .b (s.regs.rbp + 49)) &&& 8))
  | 42 => atPC base (if !s.flags.zf then 210 else 48) s
  | 48 => atPC base 55 (write s .rbx (s.regs.rbp + 200))
  | 55 => atPC base 59 (cmp s .b (s.mem.readSize .b (s.regs.rsi + 24)) 0)
  | 59 => atPC base (if s.flags.zf then 69 else 61) s
  | 61 => atPC base 65 (store (logic s .b (((s.mem.readSize .b (s.regs.rbp + 48)) ||| 32) &&& 255)) .b (s.regs.rbp + 48) (((s.mem.readSize .b (s.regs.rbp + 48)) ||| 32) &&& 255))
  | 65 => atPC base 69 (store (logic s .b (((s.mem.readSize .b (s.regs.rbx + 7)) ||| 128) &&& 255)) .b (s.regs.rbx + 7) (((s.mem.readSize .b (s.regs.rbx + 7)) ||| 128) &&& 255))
  | 69 => atPC base 72 (write s .rdi s.regs.rbx)
  | 72 => atPC base 76 (store s .q (s.regs.rsp) s.regs.r12)
  | 76 => atPC base 81 (store s .q (s.regs.rsp + 8) s.regs.r13)
  | 81 => atPC base 90 (store s .q (s.regs.rsp + 16) 6)
  | 90 => atPC base 93 (write s .rsi s.regs.rsp)
  | 93 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 576
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 98) }
  | 98 => atPC base 102 (cmp s .q s.regs.rax 1)
  | 102 => atPC base (if !s.flags.zf then 195 else 104) s
  | 104 => atPC base 108 (write s .rax (s.mem.readSize .q (s.regs.rbp + 112)))
  | 108 => atPC base 111 (cmp s .q s.regs.r12 s.regs.rax)
  | 111 => atPC base (if !s.flags.cf && !s.flags.zf then 126 else 113) s
  | 113 => atPC base 116 (cmp s .q s.regs.r13 s.regs.rax)
  | 116 => atPC base 120 (if !s.flags.cf && !s.flags.zf then write s .rax s.regs.r13 else s)
  | 120 => atPC base 124 (store s .q (s.regs.rbp + 112) s.regs.rax)
  | 124 => atPC base 195 s
  | 126 => atPC base 130 (write s .rax (s.mem.readSize .q (s.regs.rbx + 88)))
  | 130 => atPC base 133 (cmp s .q s.regs.r12 s.regs.rax)
  | 133 => atPC base (if !s.flags.cf then 156 else 135) s
  | 135 => atPC base 138 (write s .r12 s.regs.rax)
  | 138 => atPC base 142 (write s .r13 (s.mem.readSize .q (s.regs.rbx + 96)))
  | 142 => atPC base 145 (store s .b (s.regs.rbx) 5)
  | 145 => atPC base 148 (write s .rdi s.regs.rbx)
  | 148 => atPC base 151 (write s .rsi s.regs.rsp)
  | 151 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 576
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 156) }
  | 156 => atPC base 161 (write s .rdi (s.mem.readSize .q (s.regs.rsp + 32)))
  | 161 => atPC base 166 (write s .rsi (s.regs.rsp + 24))
  | 166 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 224
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 171) }
  | 171 => atPC base 174 (write s .rdi s.regs.rbp)
  | 174 => atPC base 177 (write s .rsi s.regs.rsp)
  | 177 => atPC base 180 (store s .q (s.regs.rsi) s.regs.r12)
  | 180 => atPC base 184 (store s .q (s.regs.rsi + 8) s.regs.r13)
  | 184 => atPC base 188 (store s .q (s.regs.rsi + 16) s.regs.rax)
  | 188 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 432
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 193) }
  | 193 => atPC base 210 s
  | 195 => atPC base 200 (write s .rdi (s.mem.readSize .q (s.regs.rsp + 32)))
  | 200 => atPC base 205 (write s .rsi (s.regs.rsp + 24))
  | 205 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 224
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 210) }
  | 210 => atPC base 212 (write (logic s .d 0) .rax 0)
  | 212 => atPC base 216 (write (sum s s.regs.rsp 40) .rsp (s.regs.rsp + 40))
  | 216 => atPC base 218 (write (write s .rsp (s.regs.rsp + 8)) .r13 (s.mem.readSize .q s.regs.rsp))
  | 218 => atPC base 220 (write (write s .rsp (s.regs.rsp + 8)) .r12 (s.mem.readSize .q s.regs.rsp))
  | 220 => atPC base 221 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 221 => atPC base 222 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 222 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.push .q (.reg .r12), 2⟩
  | 4 => ⟨.push .q (.reg .r13), 2⟩
  | 6 => ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 10 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 15 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 18 => ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | 23 => ⟨.lea .q .rbp {base := some .rdi, index := some .rax}, 4⟩
  | 27 => ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 31 => ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩
  | 35 => ⟨.bin .add .q (.reg .r13) (.reg .r12), 3⟩
  | 38 => ⟨.bin .test .b (.mem {base := some .rbp, disp := 49}) (.imm 8), 4⟩
  | 42 => ⟨.jcc .ne 162, 6⟩
  | 48 => ⟨.lea .q .rbx {base := some .rbp, disp := 200}, 7⟩
  | 55 => ⟨.bin .cmp .b (.mem {base := some .rsi, disp := 24}) (.imm 0), 4⟩
  | 59 => ⟨.jcc .e 8, 2⟩
  | 61 => ⟨.bin .or .b (.mem {base := some .rbp, disp := 48}) (.imm 32), 4⟩
  | 65 => ⟨.bin .or .b (.mem {base := some .rbx, disp := 7}) (.imm 128), 4⟩
  | 69 => ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 72 => ⟨.mov .q (.mem {base := some .rsp}) (.reg .r12), 4⟩
  | 76 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r13), 5⟩
  | 81 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 6), 9⟩
  | 90 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 93 => ⟨.call (.rel 478), 5⟩
  | 98 => ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩
  | 102 => ⟨.jcc .ne 91, 2⟩
  | 104 => ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 112}), 4⟩
  | 108 => ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩
  | 111 => ⟨.jcc .a 13, 2⟩
  | 113 => ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩
  | 116 => ⟨.cmov .a .q .rax (.reg .r13), 4⟩
  | 120 => ⟨.mov .q (.mem {base := some .rbp, disp := 112}) (.reg .rax), 4⟩
  | 124 => ⟨.jmp (.rel 69), 2⟩
  | 126 => ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 88}), 4⟩
  | 130 => ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩
  | 133 => ⟨.jcc .ae 21, 2⟩
  | 135 => ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | 138 => ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 96}), 4⟩
  | 142 => ⟨.mov .b (.mem {base := some .rbx}) (.imm 5), 3⟩
  | 145 => ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 148 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 151 => ⟨.call (.rel 420), 5⟩
  | 156 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩
  | 161 => ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
  | 166 => ⟨.call (.rel 53), 5⟩
  | 171 => ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | 174 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 177 => ⟨.mov .q (.mem {base := some .rsi}) (.reg .r12), 3⟩
  | 180 => ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r13), 4⟩
  | 184 => ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
  | 188 => ⟨.call (.rel 239), 5⟩
  | 193 => ⟨.jmp (.rel 15), 2⟩
  | 195 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩
  | 200 => ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
  | 205 => ⟨.call (.rel 14), 5⟩
  | 210 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 212 => ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 216 => ⟨.pop .q (.reg .r13), 2⟩
  | 218 => ⟨.pop .q (.reg .r12), 2⟩
  | 220 => ⟨.pop .q (.reg .rbp), 1⟩
  | 221 => ⟨.pop .q (.reg .rbx), 1⟩
  | _ => ⟨.ret, 1⟩

set_option maxHeartbeats 4500000 in
theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 30000000
set_option maxRecDepth 36000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (to576 : canonical (base + 576) = true)
    (to224 : canonical (base + 224) = true)
    (to432 : canonical (base + 432) = true)
    (returning : off = 222 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c210 : canonical (Quic.HeapFree.X86_64.addr base 210) = true := code 210 (by decide)
  have c69 : canonical (Quic.HeapFree.X86_64.addr base 69) = true := code 69 (by decide)
  have c195 : canonical (Quic.HeapFree.X86_64.addr base 195) = true := code 195 (by decide)
  have c126 : canonical (Quic.HeapFree.X86_64.addr base 126) = true := code 126 (by decide)
  have c156 : canonical (Quic.HeapFree.X86_64.addr base 156) = true := code 156 (by decide)
  have eq42 : Quic.HeapFree.X86_64.addr base 42 + 168#64 = Quic.HeapFree.X86_64.addr base 210 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq59 : Quic.HeapFree.X86_64.addr base 59 + 10#64 = Quic.HeapFree.X86_64.addr base 69 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq93 : Quic.HeapFree.X86_64.addr base 93 + 483#64 = base + 576 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq102 : Quic.HeapFree.X86_64.addr base 102 + 93#64 = Quic.HeapFree.X86_64.addr base 195 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq111 : Quic.HeapFree.X86_64.addr base 111 + 15#64 = Quic.HeapFree.X86_64.addr base 126 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq124 : Quic.HeapFree.X86_64.addr base 124 + 71#64 = Quic.HeapFree.X86_64.addr base 195 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq133 : Quic.HeapFree.X86_64.addr base 133 + 23#64 = Quic.HeapFree.X86_64.addr base 156 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq151 : Quic.HeapFree.X86_64.addr base 151 + 425#64 = base + 576 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq166 : Quic.HeapFree.X86_64.addr base 166 + 58#64 = base + 224 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq188 : Quic.HeapFree.X86_64.addr base 188 + 244#64 = base + 432 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq193 : Quic.HeapFree.X86_64.addr base 193 + 17#64 = Quic.HeapFree.X86_64.addr base 210 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq205 : Quic.HeapFree.X86_64.addr base 205 + 19#64 = base + 224 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      Flags.addResult, Flags.subResult, pc, addr, c210, c69, c195, c126, c156, eq42, eq59, eq93, eq102, eq111, eq124, eq133, eq151, eq166, eq188, eq193, eq205, to576, to224, to432, returning, allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp [c210, c69, c195, c126, c156, eq42, eq59, eq93, eq102, eq111, eq124, eq133, eq151, eq166, eq188, eq193, eq205, to576, to224, to432])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)

  all_goals try (constructor; unfold Quic.HeapFree.X86_64.addr; bv_omega; exact live.symm)
  all_goals try simp_all [live]
  all_goals try simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (to576 : canonical (base + 576) = true)
    (to224 : canonical (base + 224) = true)
    (to432 : canonical (base + 432) = true)
    (returning : off = 222 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code to576 to224 to432 returning) tail

end Quic.StreamAcked.X86_64
