import Proofs.QuicStreamAdvanceX86Fetch
import Proofs.QuicHeapFreeX86Effect

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 4 (write (cmp s .q s.regs.rsp 40) .rsp (s.regs.rsp - 40))
  | 4 => atPC base 7 (write s .rax (s.mem.readSize .q (s.regs.rsi)))
  | 7 => atPC base 10 (write (sum s s.regs.rax s.regs.rdi) .rax (s.regs.rax + s.regs.rdi))
  | 10 => atPC base 14 (store s .q (s.regs.rsp) s.regs.rdi)
  | 14 => atPC base 19 (store s .q (s.regs.rsp + 8) s.regs.rax)
  | 19 => atPC base 24 (write s .rcx (s.mem.readSize .q (s.regs.rsp + 8)))
  | 24 => atPC base 31 (cmp s .b (s.mem.readSize .b (s.regs.rcx + 200)) 0)
  | 31 => atPC base (if s.flags.zf then 99 else 33) s
  | 33 => atPC base 37 (write s .rax (s.mem.readSize .q (s.regs.rcx + 112)))
  | 37 => atPC base 44 (cmp s .q s.regs.rax (s.mem.readSize .q (s.regs.rcx + 208)))
  | 44 => atPC base (if s.flags.cf then 99 else 46) s
  | 46 => atPC base 53 (write s .rdx (s.mem.readSize .q (s.regs.rcx + 216)))
  | 53 => atPC base 56 (cmp s .q s.regs.rax s.regs.rdx)
  | 56 => atPC base 60 (if s.flags.cf then write s .rax s.regs.rdx else s)
  | 60 => atPC base 64 (store s .q (s.regs.rcx + 112) s.regs.rax)
  | 64 => atPC base 71 (write s .rdi (s.regs.rcx + 200))
  | 71 => atPC base 73 (write (logic s .d 0) .rax 0)
  | 73 => atPC base 78 (store s .q (s.regs.rsp + 16) s.regs.rax)
  | 78 => atPC base 87 (store s .q (s.regs.rsp + 24) 6)
  | 87 => atPC base 92 (write s .rsi (s.regs.rsp + 16))
  | 92 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 656
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 97) }
  | 97 => atPC base 19 s
  | 99 => atPC base 104 (write s .rcx (s.mem.readSize .q (s.regs.rsp + 8)))
  | 104 => atPC base 108 (write s .rdx (s.mem.readSize .q (s.regs.rcx + 72)))
  | 108 => atPC base 111 (logic s .q s.regs.rdx)
  | 111 => atPC base (if s.flags.zf then 170 else 113) s
  | 113 => atPC base 117 (write s .rdi (s.mem.readSize .q (s.regs.rsp)))
  | 117 => atPC base 122 (write s .rax (s.mem.readSize .q (s.regs.rdi + s.regs.rdx + 8)))
  | 122 => atPC base 126 (write (sum s s.regs.rax (s.mem.readSize .q (s.regs.rcx + 88))) .rax (s.regs.rax + (s.mem.readSize .q (s.regs.rcx + 88))))
  | 126 => atPC base 130 (cmp s .q s.regs.rax (s.mem.readSize .q (s.regs.rcx + 112)))
  | 130 => atPC base (if !s.flags.cf && !s.flags.zf then 170 else 132) s
  | 132 => atPC base 136 (store s .q (s.regs.rcx + 88) s.regs.rax)
  | 136 => atPC base 140 (write s .rax (s.mem.readSize .q (s.regs.rdi + s.regs.rdx)))
  | 140 => atPC base 144 (store s .q (s.regs.rcx + 72) s.regs.rax)
  | 144 => atPC base 147 (logic s .q s.regs.rax)
  | 147 => atPC base (if !s.flags.zf then 153 else 149) s
  | 149 => atPC base 153 (store s .q (s.regs.rcx + 80) s.regs.rax)
  | 153 => atPC base 158 (store s .q (s.regs.rsp + 16) s.regs.rdx)
  | 158 => atPC base 163 (write s .rsi (s.regs.rsp + 16))
  | 163 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 168 - 48680
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 168) }
  | 168 => atPC base 99 s
  | 170 => atPC base 178 (cmp s .q (s.mem.readSize .q (s.regs.rcx + 200)) 0)
  | 178 => atPC base (if !s.flags.sf then 195 else 180) s
  | 180 => atPC base 184 (write s .rax (s.mem.readSize .q (s.regs.rcx + 112)))
  | 184 => atPC base 188 (cmp s .q s.regs.rax (s.mem.readSize .q (s.regs.rcx + 96)))
  | 188 => atPC base (if s.flags.cf then 195 else 190) s
  | 190 => atPC base 195 (store (logic s .q ((s.mem.readSize .q (s.regs.rcx + 48)) ||| 64)) .q (s.regs.rcx + 48) ((s.mem.readSize .q (s.regs.rcx + 48)) ||| 64))
  | 195 => atPC base 197 (write (logic s .d 0) .rax 0)
  | 197 => atPC base 201 (write (sum s s.regs.rsp 40) .rsp (s.regs.rsp + 40))
  | 201 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 4 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 7 => ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
  | 10 => ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | 14 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | 19 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 24 => ⟨.bin .cmp .b (.mem {base := some .rcx, disp := 200}) (.imm 0), 7⟩
  | 31 => ⟨.jcc .e 66, 2⟩
  | 33 => ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 112}), 4⟩
  | 37 => ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 208}), 7⟩
  | 44 => ⟨.jcc .b 53, 2⟩
  | 46 => ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 216}), 7⟩
  | 53 => ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
  | 56 => ⟨.cmov .b .q .rax (.reg .rdx), 4⟩
  | 60 => ⟨.mov .q (.mem {base := some .rcx, disp := 112}) (.reg .rax), 4⟩
  | 64 => ⟨.lea .q .rdi {base := some .rcx, disp := 200}, 7⟩
  | 71 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 73 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
  | 78 => ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 6), 9⟩
  | 87 => ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | 92 => ⟨.call (.rel 559), 5⟩
  | 97 => ⟨.jmp (.rel (-80)), 2⟩
  | 99 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 104 => ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 72}), 4⟩
  | 108 => ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 111 => ⟨.jcc .e 57, 2⟩
  | 113 => ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | 117 => ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx, disp := 8}), 5⟩
  | 122 => ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 88}), 4⟩
  | 126 => ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 112}), 4⟩
  | 130 => ⟨.jcc .a 38, 2⟩
  | 132 => ⟨.mov .q (.mem {base := some .rcx, disp := 88}) (.reg .rax), 4⟩
  | 136 => ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, index := some .rdx}), 4⟩
  | 140 => ⟨.mov .q (.mem {base := some .rcx, disp := 72}) (.reg .rax), 4⟩
  | 144 => ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 147 => ⟨.jcc .ne 4, 2⟩
  | 149 => ⟨.mov .q (.mem {base := some .rcx, disp := 80}) (.reg .rax), 4⟩
  | 153 => ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | 158 => ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | 163 => ⟨.call (.rel (-48680)), 5⟩
  | 168 => ⟨.jmp (.rel (-71)), 2⟩
  | 170 => ⟨.bin .cmp .q (.mem {base := some .rcx, disp := 200}) (.imm 0), 8⟩
  | 178 => ⟨.jcc .ns 15, 2⟩
  | 180 => ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 112}), 4⟩
  | 184 => ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx, disp := 96}), 4⟩
  | 188 => ⟨.jcc .b 5, 2⟩
  | 190 => ⟨.bin .or .q (.mem {base := some .rcx, disp := 48}) (.imm 64), 5⟩
  | 195 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 197 => ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | _ => ⟨.ret, 1⟩

set_option maxHeartbeats 1500000 in
theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 20000000
set_option maxRecDepth 36000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 163 → canonical (base + 168 - 48680) = true)
    (receive : off = 92 → canonical (base + 656) = true)
    (returning : off = 201 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c99 : canonical (Quic.HeapFree.X86_64.addr base 99) = true := code 99 (by decide)
  have c19 : canonical (Quic.HeapFree.X86_64.addr base 19) = true := code 19 (by decide)
  have c170 : canonical (Quic.HeapFree.X86_64.addr base 170) = true := code 170 (by decide)
  have c153 : canonical (Quic.HeapFree.X86_64.addr base 153) = true := code 153 (by decide)
  have c195 : canonical (Quic.HeapFree.X86_64.addr base 195) = true := code 195 (by decide)
  have eq31 : Quic.HeapFree.X86_64.addr base 31 + 68#64 = Quic.HeapFree.X86_64.addr base 99 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq44 : Quic.HeapFree.X86_64.addr base 44 + 55#64 = Quic.HeapFree.X86_64.addr base 99 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq92 : Quic.HeapFree.X86_64.addr base 92 + 564#64 = base + 656 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq97 : Quic.HeapFree.X86_64.addr base 97 + 18446744073709551538#64 = Quic.HeapFree.X86_64.addr base 19 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq111 : Quic.HeapFree.X86_64.addr base 111 + 59#64 = Quic.HeapFree.X86_64.addr base 170 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq130 : Quic.HeapFree.X86_64.addr base 130 + 40#64 = Quic.HeapFree.X86_64.addr base 170 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq147 : Quic.HeapFree.X86_64.addr base 147 + 6#64 = Quic.HeapFree.X86_64.addr base 153 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq163 : Quic.HeapFree.X86_64.addr base 163 + 18446744073709502941#64 = base + 168 - 48680 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq168 : Quic.HeapFree.X86_64.addr base 168 + 18446744073709551547#64 = Quic.HeapFree.X86_64.addr base 99 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq178 : Quic.HeapFree.X86_64.addr base 178 + 17#64 = Quic.HeapFree.X86_64.addr base 195 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq188 : Quic.HeapFree.X86_64.addr base 188 + 7#64 = Quic.HeapFree.X86_64.addr base 195 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      Flags.addResult, Flags.subResult, pc, addr, c99, c19, c170, c153, c195, eq31, eq44, eq92, eq97, eq111, eq130, eq147, eq163, eq168, eq178, eq188, call, receive, returning, allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp [c99, c19, c170, c153, c195, eq31, eq44, eq92, eq97, eq111, eq130, eq147, eq163, eq168, eq178, eq188])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)

  all_goals try (constructor; unfold Quic.HeapFree.X86_64.addr; bv_omega; exact live.symm)
  all_goals first | have can := receive rfl | have can := call rfl
  all_goals simp [Quic.HeapFree.X86_64.addr, BitVec.add_assoc,live]
  all_goals intro bad
  all_goals exact False.elim (Bool.noConfusion (bad.symm.trans can))

theorem scalarStep {base callee : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (call : off = 163 → canonical (base + 168 - 48680) = true)
    (returning : off = 201 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base callee events (scalar base s off) t)
    (receive : off = 92 → canonical (base + 656) = true := by intro h; contradiction) :
    Steps base callee (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code call receive returning) tail

end Quic.StreamAdvance.X86_64
