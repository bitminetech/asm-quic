import Proofs.QuicRefLostX86Memory
import Proofs.QuicHeapFreeX86Effect

namespace Quic.RefLost.X86_64

open X86 Quic.Baseline Quic.RefLost.Registered
open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)

def shift16 (s : Cpu) (dst : GPR) (k : ShiftKind) : Cpu :=
  let v := if k = .shl then (s.regs.get dst) <<< 16 else (s.regs.get dst) >>> 16
  let (cf, u) := s.undefBit
  let (ofl, u) := u.undefBit
  let (af, u) := u.undefBit
  write {u with flags := Flags.shiftFlags k .q (s.regs.get dst) v 16 cf ofl af s.flags} dst v

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 1 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx)
  | 1 => atPC base 2 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbp)
  | 2 => atPC base 4 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r12)
  | 4 => atPC base 6 (store (write s .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.r13)
  | 6 => atPC base 10 (write (cmp s .q s.regs.rsp 40) .rsp (s.regs.rsp - 40))
  | 10 => atPC base 13 (write s .rbx s.regs.rdi)
  | 13 => atPC base 16 (write s .rbp (s.mem.readSize .q (s.regs.rsi)))
  | 16 => atPC base 19 (write (sum s s.regs.rbp s.regs.rbx) .rbp (s.regs.rbp + s.regs.rbx))
  | 19 => atPC base 23 (write s .r12 (s.mem.readSize .q (s.regs.rsi + 8)))
  | 23 => atPC base 26 (write (sum s s.regs.r12 s.regs.rbx) .r12 (s.regs.r12 + s.regs.rbx))
  | 26 => atPC base 30 (write s .rax (s.mem.readSize .b (s.regs.rbp) &&& 255))
  | 30 => atPC base 33 (write (logic s .d 0) .r13 0)
  | 33 => atPC base 36 (cmp s .d (s.regs.rax &&& 0xffffffff) 2)
  | 36 => atPC base (if s.flags.zf then 198 else 42) s
  | 42 => atPC base 45 (cmp s .d (s.regs.rax &&& 0xffffffff) 1)
  | 45 => atPC base (if !s.flags.zf then 116 else 47) s
  | 47 => atPC base 51 (write s .rdi (s.regs.rsi + 16))
  | 51 => atPC base 54 (write s .rsi s.regs.rsp)
  | 54 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + (-3088#64)
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 59) }
  | 59 => atPC base 63 (write s .rax (s.mem.readSize .q (s.regs.rsp)))
  | 63 => atPC base 66 (write (sum s s.regs.rax s.regs.r12) .rax (s.regs.rax + s.regs.r12))
  | 66 => atPC base 73 (logic s .q (s.mem.readSize .q (s.regs.rax) &&& 4))
  | 73 => atPC base (if !s.flags.zf then 282 else 79) s
  | 79 => atPC base 83 (write s .rcx (s.mem.readSize .q (s.regs.rbp + 8)))
  | 83 => atPC base 87 (shift16 s .rcx .shl)
  | 87 => atPC base 91 (shift16 s .rcx .shr)
  | 91 => atPC base 98 (cmp s .q s.regs.rcx (s.mem.readSize .q (s.regs.rax + 384)))
  | 98 => atPC base (if !s.flags.cf then 282 else 104) s
  | 104 => atPC base 111 (store s .q (s.regs.rax + 384) s.regs.rcx)
  | 111 => atPC base 282 s
  | 116 => atPC base 121 (write s .rcx 128)
  | 121 => atPC base 123 (cmp s .b (s.regs.rax &&& 255) 3)
  | 123 => atPC base (if s.flags.zf then 277 else 129) s
  | 129 => atPC base 134 (write s .rcx 256)
  | 134 => atPC base 136 (cmp s .b (s.regs.rax &&& 255) 5)
  | 136 => atPC base (if s.flags.zf then 277 else 142) s
  | 142 => atPC base 146 (write s .rcx (Value.writeView .w s.regs.rcx 64))
  | 146 => atPC base 148 (cmp s .b (s.regs.rax &&& 255) 6)
  | 148 => atPC base (if s.flags.zf then 277 else 150) s
  | 150 => atPC base 152 (cmp s .b (s.regs.rax &&& 255) 9)
  | 152 => atPC base (if !s.flags.zf then 168 else 154) s
  | 154 => atPC base 158 (write s .rcx (s.mem.readSize .q (s.regs.rbp + 8)))
  | 158 => atPC base 166 (store s .q (s.regs.r12 + 224) s.regs.rcx)
  | 166 => atPC base 282 s
  | 168 => atPC base 174 (write s .r13 4096)
  | 174 => atPC base 176 (cmp s .b (s.regs.rax &&& 255) 4)
  | 176 => atPC base (if s.flags.zf then 198 else 178) s
  | 178 => atPC base 184 (write s .r13 512)
  | 184 => atPC base 186 (cmp s .b (s.regs.rax &&& 255) 7)
  | 186 => atPC base (if s.flags.zf then 198 else 188) s
  | 188 => atPC base 194 (write s .r13 1024)
  | 194 => atPC base 196 (cmp s .b (s.regs.rax &&& 255) 8)
  | 196 => atPC base (if !s.flags.zf then 282 else 198) s
  | 198 => atPC base 201 (write s .rdx s.regs.rsp)
  | 201 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 352
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 206) }
  | 206 => atPC base 210 (write s .rax (s.mem.readSize .q (s.regs.rsp)))
  | 210 => atPC base 213 (logic s .q s.regs.rax)
  | 213 => atPC base (if s.flags.zf then 282 else 215) s
  | 215 => atPC base 219 (write s .rdi (s.regs.rbx + s.regs.rax))
  | 219 => atPC base 222 (logic s .q s.regs.r13)
  | 222 => atPC base (if !s.flags.zf then 271 else 224) s
  | 224 => atPC base 228 (write s .rax (s.mem.readSize .q (s.regs.rbp + 8)))
  | 228 => atPC base 232 (shift16 s .rax .shl)
  | 232 => atPC base 236 (shift16 s .rax .shr)
  | 236 => atPC base 240 (write s .rdx (s.mem.readSize .w (s.regs.rbp + 14) &&& 65535))
  | 240 => atPC base 243 (write (sum s s.regs.rdx s.regs.rax) .rdx (s.regs.rdx + s.regs.rax))
  | 243 => atPC base 247 (write s .rcx (s.mem.readSize .b (s.regs.rbp + 1) &&& 255))
  | 247 => atPC base 250 (write (logic s .d (s.regs.rcx &&& 1)) .rcx (s.regs.rcx &&& 1))
  | 250 => atPC base 253 (write s .rsi s.regs.rsp)
  | 253 => atPC base 256 (store s .q (s.regs.rsi) s.regs.rax)
  | 256 => atPC base 260 (store s .q (s.regs.rsi + 8) s.regs.rdx)
  | 260 => atPC base 264 (store s .q (s.regs.rsi + 16) s.regs.rcx)
  | 264 =>
    { s with
      regs := s.regs.set .rsp (s.regs.rsp - 8)
      rip := base + 5856
      mem := s.mem.writeSize .q (s.regs.rsp - 8) (addr base 269) }
  | 269 => atPC base 282 s
  | 271 => atPC base 275 (store (logic s .q (s.mem.readSize .q (s.regs.rdi + 48) ||| s.regs.r13)) .q (s.regs.rdi + 48) (s.mem.readSize .q (s.regs.rdi + 48) ||| s.regs.r13))
  | 275 => atPC base 282 s
  | 277 => atPC base 282 (store (logic s .q (s.mem.readSize .q (s.regs.r12 + 72) ||| s.regs.rcx)) .q (s.regs.r12 + 72) (s.mem.readSize .q (s.regs.r12 + 72) ||| s.regs.rcx))
  | 282 => atPC base 284 (write (logic s .d 0) .rax 0)
  | 284 => atPC base 288 (write (sum s s.regs.rsp 40) .rsp (s.regs.rsp + 40))
  | 288 => atPC base 290 (write (write s .rsp (s.regs.rsp + 8)) .r13 (s.mem.readSize .q s.regs.rsp))
  | 290 => atPC base 292 (write (write s .rsp (s.regs.rsp + 8)) .r12 (s.mem.readSize .q s.regs.rsp))
  | 292 => atPC base 293 (write (write s .rsp (s.regs.rsp + 8)) .rbp (s.mem.readSize .q s.regs.rsp))
  | 293 => atPC base 294 (write (write s .rsp (s.regs.rsp + 8)) .rbx (s.mem.readSize .q s.regs.rsp))
  | 294 => {write s .rsp (s.regs.rsp + 8) with rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

private def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.push .q (.reg .r12), 2⟩
  | 4 => ⟨.push .q (.reg .r13), 2⟩
  | 6 => ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 10 => ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 13 => ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩
  | 16 => ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩
  | 19 => ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 23 => ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩
  | 26 => ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩
  | 30 => ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
  | 33 => ⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩
  | 36 => ⟨.jcc .e 156, 6⟩
  | 42 => ⟨.bin .cmp .d (.reg .rax) (.imm 1), 3⟩
  | 45 => ⟨.jcc .ne 69, 2⟩
  | 47 => ⟨.lea .q .rdi {base := some .rsi, disp := 16}, 4⟩
  | 51 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 54 => ⟨.call (.rel (-3147)), 5⟩
  | 59 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | 63 => ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩
  | 66 => ⟨.bin .test .q (.mem {base := some .rax}) (.imm 4), 7⟩
  | 73 => ⟨.jcc .ne 203, 6⟩
  | 79 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩
  | 83 => ⟨.shift .shl .q (.reg .rcx) (.imm8 16), 4⟩
  | 87 => ⟨.shift .shr .q (.reg .rcx) (.imm8 16), 4⟩
  | 91 => ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rax, disp := 384}), 7⟩
  | 98 => ⟨.jcc .ae 178, 6⟩
  | 104 => ⟨.mov .q (.mem {base := some .rax, disp := 384}) (.reg .rcx), 7⟩
  | 111 => ⟨.jmp (.rel 166), 5⟩
  | 116 => ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩
  | 121 => ⟨.bin .cmp .b (.reg .rax) (.imm 3), 2⟩
  | 123 => ⟨.jcc .e 148, 6⟩
  | 129 => ⟨.mov .d (.reg .rcx) (.imm 256), 5⟩
  | 134 => ⟨.bin .cmp .b (.reg .rax) (.imm 5), 2⟩
  | 136 => ⟨.jcc .e 135, 6⟩
  | 142 => ⟨.mov .w (.reg .rcx) (.imm 64), 4⟩
  | 146 => ⟨.bin .cmp .b (.reg .rax) (.imm 6), 2⟩
  | 148 => ⟨.jcc .e 127, 2⟩
  | 150 => ⟨.bin .cmp .b (.reg .rax) (.imm 9), 2⟩
  | 152 => ⟨.jcc .ne 14, 2⟩
  | 154 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩
  | 158 => ⟨.mov .q (.mem {base := some .r12, disp := 224}) (.reg .rcx), 8⟩
  | 166 => ⟨.jmp (.rel 114), 2⟩
  | 168 => ⟨.mov .d (.reg .r13) (.imm 4096), 6⟩
  | 174 => ⟨.bin .cmp .b (.reg .rax) (.imm 4), 2⟩
  | 176 => ⟨.jcc .e 20, 2⟩
  | 178 => ⟨.mov .d (.reg .r13) (.imm 512), 6⟩
  | 184 => ⟨.bin .cmp .b (.reg .rax) (.imm 7), 2⟩
  | 186 => ⟨.jcc .e 10, 2⟩
  | 188 => ⟨.mov .d (.reg .r13) (.imm 1024), 6⟩
  | 194 => ⟨.bin .cmp .b (.reg .rax) (.imm 8), 2⟩
  | 196 => ⟨.jcc .ne 84, 2⟩
  | 198 => ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
  | 201 => ⟨.call (.rel 146), 5⟩
  | 206 => ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | 210 => ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 213 => ⟨.jcc .e 67, 2⟩
  | 215 => ⟨.lea .q .rdi {base := some .rbx, index := some .rax}, 4⟩
  | 219 => ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
  | 222 => ⟨.jcc .ne 47, 2⟩
  | 224 => ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 8}), 4⟩
  | 228 => ⟨.shift .shl .q (.reg .rax) (.imm8 16), 4⟩
  | 232 => ⟨.shift .shr .q (.reg .rax) (.imm8 16), 4⟩
  | 236 => ⟨.movx .zero .d .w .rdx (.mem {base := some .rbp, disp := 14}), 4⟩
  | 240 => ⟨.bin .add .q (.reg .rdx) (.reg .rax), 3⟩
  | 243 => ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, disp := 1}), 4⟩
  | 247 => ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩
  | 250 => ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 253 => ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | 256 => ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rdx), 4⟩
  | 260 => ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rcx), 4⟩
  | 264 => ⟨.call (.rel 5587), 5⟩
  | 269 => ⟨.jmp (.rel 11), 2⟩
  | 271 => ⟨.bin .or .q (.mem {base := some .rdi, disp := 48}) (.reg .r13), 4⟩
  | 275 => ⟨.jmp (.rel 5), 2⟩
  | 277 => ⟨.bin .or .q (.mem {base := some .r12, disp := 72}) (.reg .rcx), 5⟩
  | 282 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 284 => ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 288 => ⟨.pop .q (.reg .r13), 2⟩
  | 290 => ⟨.pop .q (.reg .r12), 2⟩
  | 292 => ⟨.pop .q (.reg .rbp), 1⟩
  | 293 => ⟨.pop .q (.reg .rbx), 1⟩
  | _ => ⟨.ret, 1⟩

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
    (toSpace : canonical (base + (-3088#64)) = true)
    (toFind : canonical (base + 352) = true)
    (toLoss : canonical (base + 5856) = true)
    (returning : off = 294 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (listedInstr off) s = scalar base s off := by
  have c198 : canonical (Quic.HeapFree.X86_64.addr base 198) = true := code 198 (by decide)
  have c116 : canonical (Quic.HeapFree.X86_64.addr base 116) = true := code 116 (by decide)
  have c282 : canonical (Quic.HeapFree.X86_64.addr base 282) = true := code 282 (by decide)
  have c277 : canonical (Quic.HeapFree.X86_64.addr base 277) = true := code 277 (by decide)
  have c168 : canonical (Quic.HeapFree.X86_64.addr base 168) = true := code 168 (by decide)
  have c271 : canonical (Quic.HeapFree.X86_64.addr base 271) = true := code 271 (by decide)
  have eq36 : Quic.HeapFree.X86_64.addr base 36 + 162#64 = Quic.HeapFree.X86_64.addr base 198 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq45 : Quic.HeapFree.X86_64.addr base 45 + 71#64 = Quic.HeapFree.X86_64.addr base 116 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq54 : Quic.HeapFree.X86_64.addr base 54 + (-3142#64) = base + (-3088#64) := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq73 : Quic.HeapFree.X86_64.addr base 73 + 209#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq98 : Quic.HeapFree.X86_64.addr base 98 + 184#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq111 : Quic.HeapFree.X86_64.addr base 111 + 171#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq123 : Quic.HeapFree.X86_64.addr base 123 + 154#64 = Quic.HeapFree.X86_64.addr base 277 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq136 : Quic.HeapFree.X86_64.addr base 136 + 141#64 = Quic.HeapFree.X86_64.addr base 277 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq148 : Quic.HeapFree.X86_64.addr base 148 + 129#64 = Quic.HeapFree.X86_64.addr base 277 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq152 : Quic.HeapFree.X86_64.addr base 152 + 16#64 = Quic.HeapFree.X86_64.addr base 168 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq166 : Quic.HeapFree.X86_64.addr base 166 + 116#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq176 : Quic.HeapFree.X86_64.addr base 176 + 22#64 = Quic.HeapFree.X86_64.addr base 198 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq186 : Quic.HeapFree.X86_64.addr base 186 + 12#64 = Quic.HeapFree.X86_64.addr base 198 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq196 : Quic.HeapFree.X86_64.addr base 196 + 86#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq201 : Quic.HeapFree.X86_64.addr base 201 + 151#64 = base + 352 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq213 : Quic.HeapFree.X86_64.addr base 213 + 69#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq222 : Quic.HeapFree.X86_64.addr base 222 + 49#64 = Quic.HeapFree.X86_64.addr base 271 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq264 : Quic.HeapFree.X86_64.addr base 264 + 5592#64 = base + 5856 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq269 : Quic.HeapFree.X86_64.addr base 269 + 13#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  have eq275 : Quic.HeapFree.X86_64.addr base 275 + 7#64 = Quic.HeapFree.X86_64.addr base 282 := by
    unfold Quic.HeapFree.X86_64.addr; bv_omega
  simp only [x86Sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [listedInstr, scalar, step, Cpu.stopped, live, Op.lockIllegal,
      wellFormed2, Operand.isMem, Operand.isImm, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem,
      Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Value.zext, Value.writeView, Size.mask, atPC, write, cmp, sum, logic, store,
      shift16, Flags.shiftCount, Flags.addResult, Flags.subResult, pc, addr, c198, c116, c282, c277, c168, c271, eq36, eq45, eq54, eq73, eq98, eq111, eq123, eq136, eq148, eq152, eq166, eq176, eq186, eq196, eq201, eq213, eq222, eq264, eq269, eq275, toSpace, toFind, toLoss, returning, allOnes, BitVec.and_assoc, BitVec.add_assoc, Scale.toVal, Cc.eval, BitVec.and_self]
  all_goals try (split <;> simp [c198, c116, c282, c277, c168, c271, eq36, eq45, eq54, eq73, eq98, eq111, eq123, eq136, eq148, eq152, eq166, eq176, eq186, eq196, eq201, eq213, eq222, eq264, eq269, eq275, toSpace, toFind, toLoss])
  all_goals try (simp [Mem.readSize, Mem.readN, Size.bytes, BitVec.and_self])
  all_goals try (simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc] at *; bv_omega)
  all_goals try (congr 1; unfold Quic.HeapFree.X86_64.addr; bv_omega)

  all_goals try (constructor; unfold Quic.HeapFree.X86_64.addr; bv_omega; exact live.symm)
  all_goals try simp_all [live]
  all_goals try simp only [Quic.HeapFree.X86_64.addr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]

theorem scalarStep {base : Address} {s t : Cpu} {events} (off : Nat) (site : off ∈ x86Sites)
    (image : readsImage s.mem.read base x86Image) (pc : s.rip = addr base off) (live : s.ms = none)
    (code : ∀ j ∈ x86Sites, canonical (addr base j) = true)
    (toSpace : canonical (base + (-3088#64)) = true)
    (toFind : canonical (base + 352) = true)
    (toLoss : canonical (base + 5856) = true)
    (returning : off = 294 → canonical (s.mem.readSize .q s.regs.rsp) = true)
    (tail : Steps base events (scalar base s off) t) :
    Steps base (observe base off s :: events) s t :=
  nextAt off (listedInstr off) site image pc live (decoded site)
    (retire_effect base s off site pc live code toSpace toFind toLoss returning) tail

end Quic.RefLost.X86_64
