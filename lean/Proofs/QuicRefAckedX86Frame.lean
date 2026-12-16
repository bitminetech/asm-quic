import Proofs.QuicRefAckedX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.RefAcked.X86_64

open X86 Quic.Baseline Quic.RefAcked.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def shift16 (s : Cpu) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then s.regs.rsi <<< 16 else s.regs.rsi >>> 16
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q s.regs.rsi v 16 cf ofl af s.flags} .rsi v

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp)
  | 2 => atPC base 6 (write (cmp s .q s.regs.rsp 40) .rsp (s.regs.rsp - 40))
  | 6 => atPC base 9 (write s .rbx s.regs.rdi)
  | 9 => atPC base 12 (write s .rbp (s.mem.readSize .q s.regs.rsi))
  | 12 => atPC base 15 (write (sum s s.regs.rbp s.regs.rbx) .rbp (s.regs.rbp + s.regs.rbx))
  | 15 => atPC base 19 (write s .rax (s.mem.readSize .b s.regs.rbp &&& 255))
  | 19 => atPC base 22 (cmp s .d (s.regs.rax &&& 0xffffffff) 2)
  | 22 => atPC base (if s.flags.zf then 29 else 24) s
  | 24 => atPC base 27 (cmp s .d (s.regs.rax &&& 0xffffffff) 7)
  | 27 => atPC base (if !s.flags.zf then 115 else 29) s
  | 29 => atPC base 32 (write s .rdx s.regs.rsp)
  | 32 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 528
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 37) }
  | 37 => atPC base 41 (write s .rax (s.mem.readSize .q s.regs.rsp))
  | 41 => atPC base 44 (logic s .q s.regs.rax)
  | 44 => atPC base (if s.flags.zf then 115 else 46) s
  | 46 => atPC base 50 (cmp s .b (s.mem.readSize .b s.regs.rbp) 7)
  | 50 => atPC base (if s.flags.zf then 103 else 52) s
  | 52 => atPC base 56 (write s .rsi (s.mem.readSize .q (s.regs.rbp + 8)))
  | 56 => atPC base 60 (shift16 s .shl)
  | 60 => atPC base 64 (shift16 s .shr)
  | 64 => atPC base 68 (write s .rdx (s.mem.readSize .w (s.regs.rbp + 14) &&& 65535))
  | 68 => atPC base 72 (write s .rcx (s.mem.readSize .b (s.regs.rbp + 1) &&& 255))
  | 72 => atPC base 75 (write (logic s .d (s.regs.rcx &&& 1)) .rcx (s.regs.rcx &&& 1))
  | 75 => atPC base 80 (store s .q (s.regs.rsp + 8) s.regs.rsi)
  | 80 => atPC base 85 (store s .q (s.regs.rsp + 16) s.regs.rdx)
  | 85 => atPC base 90 (store s .q (s.regs.rsp + 24) s.regs.rcx)
  | 90 => atPC base 93 (write s .rdi s.regs.rbx)
  | 93 => atPC base 96 (write s .rsi s.regs.rsp)
  | 96 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 5600
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 101) }
  | 101 => atPC base 115 s
  | 103 => atPC base 106 (write (sum s s.regs.rax s.regs.rbx) .rax (s.regs.rax + s.regs.rbx))
  | 106 => atPC base 110 (write s .rdi (s.regs.rax + 48))
  | 110 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 6160
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 115) }
  | 115 => atPC base 117 (write (logic s .d 0) .rax 0)
  | 117 => atPC base 121 (write (sum s s.regs.rsp 40) .rsp (s.regs.rsp + 40))
  | 121 => atPC base 122 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 122 => atPC base 123 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 123 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 6 => ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 9 => ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩
  | 12 => ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩
  | 15 => ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩
  | 19 => ⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩
  | 22 => ⟨.jcc .e 5, 2⟩
  | 24 => ⟨.bin .cmp .d (.reg .rax) (.imm 7), 3⟩
  | 27 => ⟨.jcc .ne 86, 2⟩
  | 29 => ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
  | 32 => ⟨.call (.rel 491), 5⟩
  | 37 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | 41 => ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 44 => ⟨.jcc .e 69, 2⟩
  | 46 => ⟨.bin .cmp .b (.mem {base := some .rbp}) (.imm 7), 4⟩
  | 50 => ⟨.jcc .e 51, 2⟩
  | 52 => ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8}), 4⟩
  | 56 => ⟨.shift .shl .q (.reg .rsi) (.imm8 16), 4⟩
  | 60 => ⟨.shift .shr .q (.reg .rsi) (.imm8 16), 4⟩
  | 64 => ⟨.movx .zero .d .w .rdx (.mem {base := some .rbp, disp := 14}), 4⟩
  | 68 => ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, disp := 1}), 4⟩
  | 72 => ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩
  | 75 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩
  | 80 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | 85 => ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩
  | 90 => ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 93 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 96 => ⟨.call (.rel 5499), 5⟩
  | 101 => ⟨.jmp (.rel 12), 2⟩
  | 103 => ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩
  | 106 => ⟨.lea .q .rdi {base := some .rax, disp := 48}, 4⟩
  | 110 => ⟨.call (.rel 6045), 5⟩
  | 115 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 117 => ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 121 => ⟨.pop .q (.reg .rbp), 1⟩
  | 122 => ⟨.pop .q (.reg .rbx), 1⟩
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
    (to528 : canonical (base + 528) = true)
    (to5600 : canonical (base + 5600) = true)
    (to6160 : canonical (base + 6160) = true)
    (returning : off = 123 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c29 : canonical (Quic.HeapFree.X86_64.addr base 29) = true := code 29 (by decide)
  have c115 : canonical (Quic.HeapFree.X86_64.addr base 115) = true := code 115 (by decide)
  have c103 : canonical (Quic.HeapFree.X86_64.addr base 103) = true := code 103 (by decide)
  have eq22 : Quic.HeapFree.X86_64.addr base 22 + 7#64 = Quic.HeapFree.X86_64.addr base 29 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq27 : Quic.HeapFree.X86_64.addr base 27 + 88#64 = Quic.HeapFree.X86_64.addr base 115 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq32 : Quic.HeapFree.X86_64.addr base 32 + 496#64 = base + 528 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq44 : Quic.HeapFree.X86_64.addr base 44 + 71#64 = Quic.HeapFree.X86_64.addr base 115 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq50 : Quic.HeapFree.X86_64.addr base 50 + 53#64 = Quic.HeapFree.X86_64.addr base 103 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq96 : Quic.HeapFree.X86_64.addr base 96 + 5504#64 = base + 5600 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq101 : Quic.HeapFree.X86_64.addr base 101 + 14#64 = Quic.HeapFree.X86_64.addr base 115 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq110 : Quic.HeapFree.X86_64.addr base 110 + 6050#64 = base + 6160 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      shift16, Flags.shiftCount, Flags.addResult, Flags.subResult, pc, addr, c29, c115, c103, eq22, eq27, eq32, eq44, eq50, eq96, eq101, eq110, to528, to5600, to6160, returning, allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp [c29, c115, c103, eq22, eq27, eq32, eq44, eq50, eq96, eq101, eq110, to528, to5600, to6160])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)

  all_goals try (constructor; unfold Quic.HeapFree.X86_64.addr; bv_omega; exact live.symm)
  all_goals try simp_all [live]
  all_goals try simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (to528 : canonical (base + 528) = true)
    (to5600 : canonical (base + 5600) = true)
    (to6160 : canonical (base + 6160) = true)
    (returning : off = 123 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code to528 to5600 to6160 returning) tail

end Quic.RefAcked.X86_64
