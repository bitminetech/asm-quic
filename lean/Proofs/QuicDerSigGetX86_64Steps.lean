import Proofs.QuicDerSigGetX86_64Integer

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)
open Quic.DerIntGet.X86_64
  (atPC reg write dword byteWord cmp logical arithmetic branch store returned)

def scalar (base : Address) (s : Cpu) : Nat → Cpu
  | 0 => atPC base 4 (arithmetic s .sub .q .rsp 72)
  | 1 => atPC base 9 (cmp s .q (s.mem.readSize .q (s.regs.rsi + 8)) 8)
  | 2 => branch base s .b 186 15
  | 3 => atPC base 20 (cmp s .q (s.mem.readSize .q (s.regs.rsi + 16)) 64)
  | 4 => branch base s .b 186 26
  | 5 => atPC base 31 (store s .q (s.regs.rsp + 40) s.regs.rdi)
  | 6 => atPC base 36 (store s .q (s.regs.rsp + 48) s.regs.rdx)
  | 7 => atPC base 41 (store s .q (s.regs.rsp + 56) s.regs.rcx)
  | 8 => atPC base 44 (write s .r8 (s.mem.readSize .q s.regs.rsi))
  | 9 => atPC base 48 (cmp s .q s.regs.r8 8)
  | 10 => branch base s .b 193 54
  | 11 => atPC base 58 (cmp s .q s.regs.r8 72)
  | 12 => branch base s .a 193 64
  | 13 => atPC base 67 (cmp s .b (byteWord s 0) 48)
  | 14 => branch base s .ne 193 69
  | 15 => atPC base 73 (write s .rax (byteWord s 1))
  | 16 => atPC base 77 (write s .r9 (s.regs.r8 - 2))
  | 17 => atPC base 80 (cmp s .q s.regs.rax s.regs.r9)
  | 18 => branch base s .ne 193 82
  | 19 => atPC base 86 (store s .q s.regs.rsp s.regs.r8)
  | 20 => atPC base 95 (store s .q (s.regs.rsp + 8) 2)
  | 21 => atPC base 104 (store s .q (s.regs.rsp + 16) 8)
  | 22 => atPC base 113 (store s .q (s.regs.rsp + 24) 32)
  | 23 => atPC base 116 (write s .rsi s.regs.rsp)
  | 24 => atPC base 121 (write s .rdx (s.regs.rsp + 32))
  | 25 => jumpCall s (address base 126) (base - 224)
  | 26 => atPC base 131 (write s .rax (s.mem.readSize .q (s.regs.rsp + 32)))
  | 27 => atPC base 134 (logical s .q s.regs.rax)
  | 28 => branch base s .e 193 136
  | 29 => atPC base 141 (store s .q (s.regs.rsp + 8) s.regs.rax)
  | 30 => atPC base 146 (write s .rdi (s.mem.readSize .q (s.regs.rsp + 40)))
  | 31 => atPC base 149 (write s .rsi s.regs.rsp)
  | 32 => atPC base 154 (write s .rdx (s.regs.rsp + 32))
  | 33 => atPC base 159 (write s .rcx (s.mem.readSize .q (s.regs.rsp + 56)))
  | 34 => atPC base 163 (arithmetic s .add .q .rcx 32)
  | 35 => jumpCall s (address base 168) (base - 224)
  | 36 => atPC base 173 (write s .rax (s.mem.readSize .q (s.regs.rsp + 32)))
  | 37 => atPC base 177 (cmp s .q s.regs.rax (s.mem.readSize .q s.regs.rsp))
  | 38 => branch base s .ne 193 179
  | 39 => atPC base 184 (write s .rax 1)
  | 40 => atPC base 195 s
  | 41 => atPC base 191 (write s .rax 1)
  | 42 => atPC base 205 s
  | 43 => atPC base 195 (write (logical s .d 0) .rax 0)
  | 44 => atPC base 200 (write s .rdx (s.mem.readSize .q (s.regs.rsp + 48)))
  | 45 => atPC base 203 (store s .q s.regs.rdx s.regs.rax)
  | 46 => atPC base 205 (write (logical s .d 0) .rax 0)
  | 47 => atPC base 209 (arithmetic s .add .q .rsp 72)
  | 48 => returned s
  | _ => s

private theorem qMask (a : Address) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

private theorem byteMask (b : BitVec 8) :
    b.setWidth 64 &&& 255#64 = b.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod (n := 8)]
  have hb := b.isLt
  simp only [BitVec.toNat_setWidth, Nat.reducePow]
  omega

private theorem codeAddress (base : Address) (i j : Nat) :
    address base i + BitVec.ofNat 64 j = address base (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

set_option hygiene false in
local macro "solveWrapperStep" : tactic => `(tactic| (
    have returnCanonical := ret
    try specialize returnCanonical rfl
    simp [scalar, step, Cpu.stopped, live, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
        Cpu.setFlags, Cpu.undefBit, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setRipChecked,
        Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.zext, Value.writeView, Size.mask,
        Flags.shiftCount, atPC, reg, write, dword, byteWord, cmp, logical, arithmetic, branch, store,
        returned, pc, codeAddress, c186, c193, c195, c205, callee, jumpCall, Cpu.push, returnCanonical, qMask, BitVec.and_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg, Scale.toVal, Flags.addResult, Flags.subResult,
        BitVec.and_self]
    all_goals try (split <;> simp_all [BitVec.sub_eq_add_neg])
    all_goals try (simp [Mem.readSize, Mem.readN, address, Size.bytes, byteMask])
    all_goals try (simp [Flags.addResult, Flags.subResult, Value.trunc, Size.mask, qMask, BitVec.and_assoc])
    all_goals try (rw [BitVec.and_assoc]; rfl)
    all_goals try rfl
    all_goals try
      intro bad
      first | exact Bool.noConfusion (c186.symm.trans bad) | exact Bool.noConfusion (c193.symm.trans bad) |
        exact Bool.noConfusion (c195.symm.trans bad) | exact Bool.noConfusion (c205.symm.trans bad)
  ))

theorem scalarStep (base : Address) (s : Cpu) (i : Fin table.length)
    (pc : s.rip = address base (offset i)) (live : s.ms = none)
    (code : ∀ n ∈ offsetsX86_64, canonical (address base n) = true)
    (callee : canonical (base - 224) = true)
    (ret : i.val = 48 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (inst i) s = scalar base s i.val := by
  obtain ⟨n, hn⟩ := i
  change n < 49 at hn
  have c186 : canonical (base + 186#64) = true := code 186 (by decide)
  have c193 : canonical (base + 193#64) = true := code 193 (by decide)
  have c195 : canonical (base + 195#64) = true := code 195 (by decide)
  have c205 : canonical (base + 205#64) = true := code 205 (by decide)
  clear code
  have sites : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 := by omega
  -- Normalize the decoded opcode and offset before simplifying machine semantics.
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change s.rip = base + 0#64 at pc
    change step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 4#64 at pc
    change step ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 8), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 9#64 at pc
    change step ⟨.jcc .b 171, 6⟩ s = _
    solveWrapperStep
  · change s.rip = base + 15#64 at pc
    change step ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 16}) (.imm 64), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 20#64 at pc
    change step ⟨.jcc .b 160, 6⟩ s = _
    solveWrapperStep
  · change s.rip = base + 26#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdi), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 31#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 36#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rcx), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 41#64 at pc
    change step ⟨.mov .q (.reg .r8) (.mem {base := some .rsi}), 3⟩ s = _
    solveWrapperStep
  · change s.rip = base + 44#64 at pc
    change step ⟨.bin .cmp .q (.reg .r8) (.imm 8), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 48#64 at pc
    change step ⟨.jcc .b 139, 6⟩ s = _
    solveWrapperStep
  · change s.rip = base + 54#64 at pc
    change step ⟨.bin .cmp .q (.reg .r8) (.imm 72), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 58#64 at pc
    change step ⟨.jcc .a 129, 6⟩ s = _
    solveWrapperStep
  · change s.rip = base + 64#64 at pc
    change step ⟨.bin .cmp .b (.mem {base := some .rdi}) (.imm 48), 3⟩ s = _
    solveWrapperStep
  · change s.rip = base + 67#64 at pc
    change step ⟨.jcc .ne 124, 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 69#64 at pc
    change step ⟨.movx .zero .d .b .rax (.mem {base := some .rdi, disp := 1}), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 73#64 at pc
    change step ⟨.lea .q .r9 {base := some .r8, disp := -2}, 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 77#64 at pc
    change step ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩ s = _
    solveWrapperStep
  · change s.rip = base + 80#64 at pc
    change step ⟨.jcc .ne 111, 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 82#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 86#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 2), 9⟩ s = _
    solveWrapperStep
  · change s.rip = base + 95#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 8), 9⟩ s = _
    solveWrapperStep
  · change s.rip = base + 104#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 32), 9⟩ s = _
    solveWrapperStep
  · change s.rip = base + 113#64 at pc
    change step ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ s = _
    solveWrapperStep
  · change s.rip = base + 116#64 at pc
    change step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 121#64 at pc
    change step ⟨.call (.rel (-350)), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 126#64 at pc
    change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 131#64 at pc
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = _
    solveWrapperStep
  · change s.rip = base + 134#64 at pc
    change step ⟨.jcc .e 57, 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 136#64 at pc
    change step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 141#64 at pc
    change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 40}), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 146#64 at pc
    change step ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ s = _
    solveWrapperStep
  · change s.rip = base + 149#64 at pc
    change step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 154#64 at pc
    change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 159#64 at pc
    change step ⟨.bin .add .q (.reg .rcx) (.imm 32), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 163#64 at pc
    change step ⟨.call (.rel (-392)), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 168#64 at pc
    change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 173#64 at pc
    change step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 177#64 at pc
    change step ⟨.jcc .ne 14, 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 179#64 at pc
    change step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 184#64 at pc
    change step ⟨.jmp (.rel 9), 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 186#64 at pc
    change step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 191#64 at pc
    change step ⟨.jmp (.rel 12), 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 193#64 at pc
    change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 195#64 at pc
    change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩ s = _
    solveWrapperStep
  · change s.rip = base + 200#64 at pc
    change step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ s = _
    solveWrapperStep
  · change s.rip = base + 203#64 at pc
    change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
    solveWrapperStep
  · change s.rip = base + 205#64 at pc
    change step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s = _
    solveWrapperStep
  · change s.rip = base + 209#64 at pc
    change step ⟨.ret, 1⟩ s = _
    solveWrapperStep


theorem executeScalar {base integer : Address} {s : Cpu} (img : HasImage base s.mem)
    (i : Fin table.length) (pc : s.rip = address base (offset i)) (live : s.ms = none)
    (code : ∀ n ∈ offsetsX86_64, canonical (address base n) = true)
    (callee : canonical (base - 224) = true)
    (ret : i.val = 48 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Executes base integer [observe (inst i) s] s (scalar base s i.val) := by
  rw [← scalarStep base s i pc live code callee ret]
  exact .next live (fetchImage img i pc) (.stop _)

end Quic.DerSigGet.X86_64
