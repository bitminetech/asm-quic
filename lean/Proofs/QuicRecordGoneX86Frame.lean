import Proofs.QuicRecordGoneX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.RecordGone.X86_64

open X86 Quic.Baseline Quic.RecordGone.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def shift16 (s : Cpu) (dst : GPR) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then (s.regs.get dst) <<< 16 else (s.regs.get dst) >>> 16
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q (s.regs.get dst) v 16 cf ofl af s.flags} dst v

def shift32 (s : Cpu) (dst : GPR) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then (s.regs.get dst) <<< 32 else (s.regs.get dst) >>> 32
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q (s.regs.get dst) v 32 cf ofl af s.flags} dst v

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp)
  | 2 => atPC base 4 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r12)
  | 4 => atPC base 6 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r13)
  | 6 => atPC base 8 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r14)
  | 8 => atPC base 10 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r15)
  | 10 => atPC base 14 (write (cmp s .q s.regs.rsp 72) .rsp (s.regs.rsp - 72))
  | 14 => atPC base 17 (write s .r15 s.regs.rdi)
  | 17 => atPC base 20 (write s .rbx (s.mem.readSize .q (s.regs.rsi)))
  | 20 => atPC base 24 (write s .rbp (s.mem.readSize .q (s.regs.rsi + 8)))
  | 24 => atPC base 28 (write s .r12 (s.mem.readSize .q (s.regs.rsi + 16)))
  | 28 => atPC base 31 (write (sum s s.regs.rbx s.regs.r15) .rbx (s.regs.rbx + s.regs.r15))
  | 31 => atPC base 34 (write (sum s s.regs.rbp s.regs.r15) .rbp (s.regs.rbp + s.regs.r15))
  | 34 => atPC base 38 (write s .r13 (s.mem.readSize .q (s.regs.rbp + 16)))
  | 38 => atPC base 41 (write s .rax s.regs.r13)
  | 41 => atPC base 47 (write (logic s .q (s.regs.rax &&& (-16777217#64))) .rax (s.regs.rax &&& (-16777217#64)))
  | 47 => atPC base 51 (store s .q (s.regs.rbp + 16) s.regs.rax)
  | 51 => atPC base 58 (logic s .d (s.regs.r13 &&& 67108864))
  | 58 => atPC base (if s.flags.zf then 85 else 60) s
  | 60 => atPC base 64 (write s .rax (s.regs.r13 &&& 65535))
  | 64 => atPC base 71 (write s .rcx (s.mem.readSize .q (s.regs.rbx + 2224)))
  | 71 => atPC base 74 (write (cmp s .q s.regs.rcx s.regs.rax) .rcx (s.regs.rcx - s.regs.rax))
  | 74 => atPC base (if !s.flags.cf then 78 else 76) s
  | 76 => atPC base 78 (write (logic s .d 0) .rcx 0)
  | 78 => atPC base 85 (store s .q (s.regs.rbx + 2224) s.regs.rcx)
  | 85 => atPC base 92 (logic s .d (s.regs.r13 &&& 33554432))
  | 92 => atPC base (if s.flags.zf then 156 else 94) s
  | 94 => atPC base 97 (write s .rsi s.regs.r13)
  | 97 => atPC base 101 (shift16 s .rsi .shr)
  | 101 => atPC base 105 (write s .rsi (s.regs.rsi &&& 255))
  | 105 => atPC base 110 (store s .q (s.regs.rsp + 32) s.regs.rsi)
  | 110 => atPC base 115 (write s .rdi (s.regs.rsp + 32))
  | 115 => atPC base 120 (write s .rsi (s.regs.rsp + 40))
  | 120 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + (-2304#64)
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 125) }
  | 125 => atPC base 130 (write s .rax (s.mem.readSize .q (s.regs.rsp + 40)))
  | 130 => atPC base 134 (write s .rax (s.regs.rbx + s.regs.rax))
  | 134 => atPC base 141 (write s .rcx (s.mem.readSize .q (s.regs.rax + 488)))
  | 141 => atPC base 144 (logic s .q s.regs.rcx)
  | 144 => atPC base (if s.flags.zf then 149 else 146) s
  | 146 => atPC base 149 (write {s with flags := Flags.dec .q s.regs.rcx s.flags} .rcx (s.regs.rcx - 1))
  | 149 => atPC base 156 (store s .q (s.regs.rax + 488) s.regs.rcx)
  | 156 => atPC base 159 (write s .rax s.regs.r13)
  | 159 => atPC base 163 (shift32 s .rax .shr)
  | 163 => atPC base 168 (write (logic s .d (s.regs.rax &&& 255)) .rax (s.regs.rax &&& 255))
  | 168 => atPC base 173 (store s .q (s.regs.rsp + 8) s.regs.rax)
  | 173 => atPC base 177 (write s .rax (s.regs.rbp + 24))
  | 177 => atPC base 180 (write (cmp s .q s.regs.rax s.regs.r15) .rax (s.regs.rax - s.regs.r15))
  | 180 => atPC base 185 (store s .q (s.regs.rsp + 32) s.regs.rax)
  | 185 => atPC base 188 (write (cmp s .q s.regs.rbx s.regs.r15) .rbx (s.regs.rbx - s.regs.r15))
  | 188 => atPC base 194 (cmp s .q (s.mem.readSize .q (s.regs.rsp + 8)) 0)
  | 194 => atPC base (if s.flags.zf then 246 else 196) s
  | 196 => atPC base 199 (write s .rdi s.regs.r15)
  | 199 => atPC base 204 (write s .rsi (s.regs.rsp + 32))
  | 204 => atPC base 207 (logic s .q s.regs.r12)
  | 207 => atPC base (if s.flags.zf then 216 else 209) s
  | 209 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 608
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 214) }
  | 214 => atPC base 233 s
  | 216 => atPC base 220 (store s .q (s.regs.rsi + 8) s.regs.rbx)
  | 220 => atPC base 224 (write s .rax ((s.mem.readSize .b (s.regs.rbp + 18)) &&& 255))
  | 224 => atPC base 228 (store s .q (s.regs.rsi + 16) s.regs.rax)
  | 228 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 784
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 233) }
  | 233 => atPC base 239 (store (sum s (s.mem.readSize .q (s.regs.rsp + 32)) 16) .q (s.regs.rsp + 32) ((s.mem.readSize .q (s.regs.rsp + 32)) + 16))
  | 239 => atPC base 244 (store {s with flags := Flags.dec .q (s.mem.readSize .q (s.regs.rsp + 8)) s.flags} .q (s.regs.rsp + 8) ((s.mem.readSize .q (s.regs.rsp + 8)) - 1))
  | 244 => atPC base 188 s
  | 246 => atPC base 248 (write (logic s .d 0) .rax 0)
  | 248 => atPC base 252 (write (sum s s.regs.rsp 72) .rsp (s.regs.rsp + 72))
  | 252 => atPC base 254 (write (write s .rsp (s.regs.rsp + 8)) .r15 (s.mem.readSize .q s.regs.rsp))
  | 254 => atPC base 256 (write (write s .rsp (s.regs.rsp + 8)) .r14 (s.mem.readSize .q s.regs.rsp))
  | 256 => atPC base 258 (write (write s .rsp (s.regs.rsp + 8)) .r13 (s.mem.readSize .q s.regs.rsp))
  | 258 => atPC base 260 (write (write s .rsp (s.regs.rsp + 8)) .r12 (s.mem.readSize .q s.regs.rsp))
  | 260 => atPC base 261 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 261 => atPC base 262 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 262 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.push .q (.reg .r12), 2⟩
  | 4 => ⟨.push .q (.reg .r13), 2⟩
  | 6 => ⟨.push .q (.reg .r14), 2⟩
  | 8 => ⟨.push .q (.reg .r15), 2⟩
  | 10 => ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩
  | 14 => ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 17 => ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 20 => ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 24 => ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩
  | 28 => ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | 31 => ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩
  | 34 => ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 16}), 4⟩
  | 38 => ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | 41 => ⟨.bin .and .q (.reg .rax) (.imm (-16777217)), 6⟩
  | 47 => ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩
  | 51 => ⟨.bin .test .d (.reg .r13) (.imm 67108864), 7⟩
  | 58 => ⟨.jcc .e 25, 2⟩
  | 60 => ⟨.movx .zero .d .w .rax (.reg .r13), 4⟩
  | 64 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2224}), 7⟩
  | 71 => ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
  | 74 => ⟨.jcc .ae 2, 2⟩
  | 76 => ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 78 => ⟨.mov .q (.mem {base := some .rbx, disp := 2224}) (.reg .rcx), 7⟩
  | 85 => ⟨.bin .test .d (.reg .r13) (.imm 33554432), 7⟩
  | 92 => ⟨.jcc .e 62, 2⟩
  | 94 => ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | 97 => ⟨.shift .shr .q (.reg .rsi) (.imm8 16), 4⟩
  | 101 => ⟨.movx .zero .d .b .rsi (.reg .rsi), 4⟩
  | 105 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
  | 110 => ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | 115 => ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | 120 => ⟨.call (.rel (-2429)), 5⟩
  | 125 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | 130 => ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | 134 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 488}), 7⟩
  | 141 => ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 144 => ⟨.jcc .e 3, 2⟩
  | 146 => ⟨.un .dec .q (.reg .rcx), 3⟩
  | 149 => ⟨.mov .q (.mem {base := some .rax, disp := 488}) (.reg .rcx), 7⟩
  | 156 => ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | 159 => ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩
  | 163 => ⟨.bin .and .d (.reg .rax) (.imm 255), 5⟩
  | 168 => ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | 173 => ⟨.lea .q .rax {base := some .rbp, disp := 24}, 4⟩
  | 177 => ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | 180 => ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | 185 => ⟨.bin .sub .q (.reg .rbx) (.reg .r15), 3⟩
  | 188 => ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩
  | 194 => ⟨.jcc .e 50, 2⟩
  | 196 => ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 199 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 204 => ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
  | 207 => ⟨.jcc .e 7, 2⟩
  | 209 => ⟨.call (.rel 394), 5⟩
  | 214 => ⟨.jmp (.rel 17), 2⟩
  | 216 => ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rbx), 4⟩
  | 220 => ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, disp := 18}), 4⟩
  | 224 => ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
  | 228 => ⟨.call (.rel 551), 5⟩
  | 233 => ⟨.bin .add .q (.mem {base := some .rsp, disp := 32}) (.imm 16), 6⟩
  | 239 => ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩
  | 244 => ⟨.jmp (.rel (-58)), 2⟩
  | 246 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 248 => ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩
  | 252 => ⟨.pop .q (.reg .r15), 2⟩
  | 254 => ⟨.pop .q (.reg .r14), 2⟩
  | 256 => ⟨.pop .q (.reg .r13), 2⟩
  | 258 => ⟨.pop .q (.reg .r12), 2⟩
  | 260 => ⟨.pop .q (.reg .rbp), 1⟩
  | 261 => ⟨.pop .q (.reg .rbx), 1⟩
  | _ => ⟨.ret, 1⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 4500000 in
theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 60000000
set_option maxRecDepth 36000
set_option linter.unusedSimpArgs false

theorem retire_effect (base : Address) (s : Cpu) (off : Nat) (member : off ∈ x86Sites)
    (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (toSpace : canonical (base + (-2304#64)) = true)
    (toAck : canonical (base + 608) = true)
    (toLoss : canonical (base + 784) = true)
    (returning : off = 262 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c85 : canonical (Quic.HeapFree.X86_64.addr base 85) = true := code 85 (by decide)
  have c78 : canonical (Quic.HeapFree.X86_64.addr base 78) = true := code 78 (by decide)
  have c156 : canonical (Quic.HeapFree.X86_64.addr base 156) = true := code 156 (by decide)
  have c149 : canonical (Quic.HeapFree.X86_64.addr base 149) = true := code 149 (by decide)
  have c246 : canonical (Quic.HeapFree.X86_64.addr base 246) = true := code 246 (by decide)
  have c216 : canonical (Quic.HeapFree.X86_64.addr base 216) = true := code 216 (by decide)
  have c233 : canonical (Quic.HeapFree.X86_64.addr base 233) = true := code 233 (by decide)
  have c188 : canonical (Quic.HeapFree.X86_64.addr base 188) = true := code 188 (by decide)
  have eq58 : Quic.HeapFree.X86_64.addr base 58 + 27#64 = Quic.HeapFree.X86_64.addr base 85 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq74 : Quic.HeapFree.X86_64.addr base 74 + 4#64 = Quic.HeapFree.X86_64.addr base 78 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq92 : Quic.HeapFree.X86_64.addr base 92 + 64#64 = Quic.HeapFree.X86_64.addr base 156 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq120 : Quic.HeapFree.X86_64.addr base 120 + (-2424#64) = base + (-2304#64) := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq144 : Quic.HeapFree.X86_64.addr base 144 + 5#64 = Quic.HeapFree.X86_64.addr base 149 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq194 : Quic.HeapFree.X86_64.addr base 194 + 52#64 = Quic.HeapFree.X86_64.addr base 246 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq207 : Quic.HeapFree.X86_64.addr base 207 + 9#64 = Quic.HeapFree.X86_64.addr base 216 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq209 : Quic.HeapFree.X86_64.addr base 209 + 399#64 = base + 608 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq214 : Quic.HeapFree.X86_64.addr base 214 + 19#64 = Quic.HeapFree.X86_64.addr base 233 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq228 : Quic.HeapFree.X86_64.addr base 228 + 556#64 = base + 784 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq244 : Quic.HeapFree.X86_64.addr base 244 + (-56#64) = Quic.HeapFree.X86_64.addr base 188 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      shift16, shift32, Flags.shiftCount, Flags.addResult, Flags.subResult, pc, addr, c85, c78, c156, c149, c246, c216, c233, c188, eq58, eq74, eq92, eq120, eq144, eq194, eq207, eq209, eq214, eq228, eq244, toSpace, toAck, toLoss, returning, allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp [c85, c78, c156, c149, c246, c216, c233, c188, eq58, eq74, eq92, eq120, eq144, eq194, eq207, eq209, eq214, eq228, eq244, toSpace, toAck, toLoss])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)

  all_goals try (constructor; unfold Quic.HeapFree.X86_64.addr; bv_omega; exact live.symm)
  all_goals try simp_all [live]
  all_goals try simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (toSpace : canonical (base + (-2304#64)) = true)
    (toAck : canonical (base + 608) = true)
    (toLoss : canonical (base + 784) = true)
    (returning : off = 262 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code toSpace toAck toLoss returning) tail

end Quic.RecordGone.X86_64
