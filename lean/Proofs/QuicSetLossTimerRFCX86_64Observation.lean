import Expected.QuicSetLossTimerRFCX86_64Observation
import Proofs.QuicSetLossTimerRFCX86_64Execution

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- These definitions are definitionally equal to the two imported decoders.
Local copies let the matcher eliminators be generated with the proof's
heartbeat budget while keeping the checked decoder sources byte-identical. -/
private def timerDecode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x18 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
  | 0x48 :: 0x89 :: 0xfb :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩
  | 0x49 :: 0xc7 :: 0xc4 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .r12) (.imm (-1)), 7⟩
  | 0x31 :: 0xed :: _ => some ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0x48 :: 0x89 :: 0x34 :: 0x24 :: _ => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩
  | 0x48 :: 0x8d :: 0x3c :: 0x24 :: _ => some ⟨.lea .q .rdi {base := some .rsp}, 4⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x08 :: _ => some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
  | 0xe8 :: 0x70 :: 0xed :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4752)), 5⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 0x48 :: 0x8d :: 0x04 :: 0x03 :: _ => some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | 0x48 :: 0x8b :: 0x48 :: 0x38 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩
  | 0x4c :: 0x39 :: 0xe1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
  | 0x73 :: 0x03 :: _ => some ⟨.jcc .ae 3, 2⟩
  | 0x49 :: 0x89 :: 0xcc :: _ => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | 0x48 :: 0xff :: 0xc5 :: _ => some ⟨.un .inc .q (.reg .rbp), 3⟩
  | 0x48 :: 0x83 :: 0xfd :: 0x03 :: _ => some ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩
  | 0x72 :: 0xcd :: _ => some ⟨.jcc .b (-51), 2⟩
  | 0x49 :: 0x83 :: 0xfc :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  | 0x0f :: 0x85 :: 0xf9 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 249, 6⟩
  | 0x48 :: 0x83 :: 0x7b :: 0x08 :: 0x03 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩
  | 0x0f :: 0x83 :: 0xee :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 238, 6⟩
  | 0xe8 :: 0x26 :: 0xed :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4826)), 5⟩
  | 0x49 :: 0x89 :: 0xc5 :: _ => some ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩
  | 0x49 :: 0x83 :: 0xbd :: 0xe8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .r13, disp := 488}) (.imm 0), 8⟩
  | 0x74 :: 0x56 :: _ => some ⟨.jcc .e 86, 2⟩
  | 0x48 :: 0x83 :: 0xfd :: 0x02 :: _ => some ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  | 0x75 :: 0x0a :: _ => some ⟨.jcc .ne 10, 2⟩
  | 0x48 :: 0xf7 :: 0x43 :: 0x48 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  | 0x74 :: 0x46 :: _ => some ⟨.jcc .e 70, 2⟩
  | 0x48 :: 0x89 :: 0xdf :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x48 :: 0x8d :: 0x34 :: 0x24 :: _ => some ⟨.lea .q .rsi {base := some .rsp}, 4⟩
  | 0x48 :: 0x8d :: 0x54 :: 0x24 :: 0x08 :: _ => some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  | 0xe8 :: 0x68 :: 0xee :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4504)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x07 :: _ => some ⟨.jcc .ne 7, 2⟩
  | 0xeb :: 0x07 :: _ => some ⟨.jmp (.rel 7), 2⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | 0x49 :: 0x03 :: 0x45 :: 0x40 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .r13, disp := 64}), 4⟩
  | 0x72 :: 0x06 :: _ => some ⟨.jcc .b 6, 2⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩
  | 0x4c :: 0x39 :: 0xe0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩
  | 0x49 :: 0x89 :: 0xc4 :: _ => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | 0x0f :: 0x82 :: 0x72 :: 0xff :: 0xff :: 0xff :: _ => some ⟨.jcc .b (-142), 6⟩
  | 0x75 :: 0x58 :: _ => some ⟨.jcc .ne 88, 2⟩
  | 0x48 :: 0x83 :: 0x7b :: 0x10 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | 0x75 :: 0x51 :: _ => some ⟨.jcc .ne 81, 2⟩
  | 0x75 :: 0x47 :: _ => some ⟨.jcc .ne 71, 2⟩
  | 0xbe :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rsi) (.imm 0), 5⟩
  | 0xe8 :: 0xfc :: 0xed :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4612)), 5⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
  | 0x48 :: 0x03 :: 0x01 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
  | 0x4c :: 0x89 :: 0xa3 :: 0x00 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rbx, disp := 2304}) (.reg .r12), 7⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x18 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

private def periodDecode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x83 :: 0xfe :: 0x02 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩
  | 0x77 :: 0x5d :: _ => some ⟨.jcc .a 93, 2⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0x8b :: 0x87 :: 0xe8 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 2280}), 7⟩
  | 0x49 :: 0x89 :: 0xc0 :: _ => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | 0x49 :: 0xc1 :: 0xe8 :: 0x3e :: _ => some ⟨.shift .shr .q (.reg .r8) (.imm8 62), 4⟩
  | 0x75 :: 0x4d :: _ => some ⟨.jcc .ne 77, 2⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x02 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩
  | 0x41 :: 0xb8 :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩
  | 0x4c :: 0x39 :: 0xc0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | 0x49 :: 0x0f :: 0x42 :: 0xc0 :: _ => some ⟨.cmov .b .q .rax (.reg .r8), 4⟩
  | 0x48 :: 0x03 :: 0x87 :: 0xe0 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2272}), 7⟩
  | 0x72 :: 0x33 :: _ => some ⟨.jcc .b 51, 2⟩
  | 0x75 :: 0x09 :: _ => some ⟨.jcc .ne 9, 2⟩
  | 0x48 :: 0x03 :: 0x87 :: 0x30 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2096}), 7⟩
  | 0x72 :: 0x24 :: _ => some ⟨.jcc .b 36, 2⟩
  | 0x48 :: 0x8b :: 0x8f :: 0xf8 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 2296}), 7⟩
  | 0x48 :: 0x83 :: 0xf9 :: 0x40 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.imm 64), 4⟩
  | 0x73 :: 0x17 :: _ => some ⟨.jcc .ae 23, 2⟩
  | 0x48 :: 0xd3 :: 0xe0 :: _ => some ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | 0x49 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
  | 0x49 :: 0xd3 :: 0xe9 :: _ => some ⟨.shift .shr .q (.reg .r9) .cl, 3⟩
  | 0x4d :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
  | 0x75 :: 0x06 :: _ => some ⟨.jcc .ne 6, 2⟩
  | 0x48 :: 0x89 :: 0x02 :: _ => some ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | _ => none

private theorem old_timer_step (s : Cpu) (bytes : List UInt8) (i : Instr)
    (decoded : Quic.SetLossTimer.X86_64.decode bytes = some i) (active : s.ms = none) :
    extraNonvolatiles (step i s) = extraNonvolatiles s ∧ wordOnly (observe i s) := by
  change timerDecode bytes = some i at decoded
  unfold timerDecode at decoded
  split at decoded <;> simp only [Option.some.injEq, reduceCtorEq] at decoded
  all_goals subst i
  all_goals
    constructor
    · simp [step, Cpu.stopped, active, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Regs.get, Regs.set, extraNonvolatiles]
      all_goals (repeat' split) <;> exact ⟨rfl, rfl⟩
    · simp [observe, Quic.PTOPeriod.X86_64.observe, wordOnly, Size.bytes]

private def correctedDecode : List UInt8 → Option Instr
  | 0xe8 :: 0x00 :: 0xea :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5632)), 5⟩
  | 0x0f :: 0x85 :: 0x4e :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne (334), 6⟩
  | 0x0f :: 0x83 :: 0x43 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae (323), 6⟩
  | 0x74 :: 0x3a :: _ => some ⟨.jcc .e (58), 2⟩
  | 0x48 :: 0xf7 :: 0x43 :: 0x48 :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 32), 8⟩
  | 0x75 :: 0x30 :: _ => some ⟨.jcc .ne (48), 2⟩
  | 0x48 :: 0x8b :: 0x83 :: 0x30 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2352}), 7⟩
  | 0xb9 :: 0x03 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rcx) (.imm 3), 5⟩
  | 0x48 :: 0xf7 :: 0xe1 :: _ => some ⟨.muldiv .mul .q (.reg .rcx), 3⟩
  | 0x48 :: 0x8b :: 0x8b :: 0x38 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2360}), 7⟩
  | 0x45 :: 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
  | 0x48 :: 0x81 :: 0xc1 :: 0xb0 :: 0x04 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rcx) (.imm 1200), 7⟩
  | 0x49 :: 0x83 :: 0xd2 :: 0x00 :: _ => some ⟨.bin .adc .q (.reg .r10) (.imm 0), 4⟩
  | 0x48 :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x4c :: 0x19 :: 0xd2 :: _ => some ⟨.bin .sbb .q (.reg .rdx) (.reg .r10), 3⟩
  | 0x0f :: 0x82 :: 0x02 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .b (258), 6⟩
  | 0xe8 :: 0x75 :: 0xe9 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5771)), 5⟩
  | 0xe8 :: 0x77 :: 0xea :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5513)), 5⟩
  | 0x75 :: 0x6c :: _ => some ⟨.jcc .ne (108), 2⟩
  | 0x75 :: 0x62 :: _ => some ⟨.jcc .ne (98), 2⟩
  | 0x75 :: 0x5b :: _ => some ⟨.jcc .ne (91), 2⟩
  | 0x48 :: 0x83 :: 0xbb :: 0x58 :: 0x03 :: 0x00 :: 0x00 :: 0xff :: _ => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 856}) (.imm (-1)), 8⟩
  | 0xe8 :: 0xf7 :: 0xe9 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-5641)), 5⟩
  | bytes => Quic.SetLossTimer.X86_64.decode bytes

private theorem timer_step (s : Cpu) (bytes : List UInt8) (i : Instr)
    (decoded : decode bytes = some i) (active : s.ms = none) :
    extraNonvolatiles (step i s) = extraNonvolatiles s ∧ wordOnly (observe i s) := by
  change correctedDecode bytes = some i at decoded
  unfold correctedDecode at decoded
  split at decoded
  all_goals first | exact old_timer_step s _ _ decoded active | (simp only [Option.some.injEq] at decoded; subst i)
  all_goals
    constructor
    · simp [step, Cpu.stopped, active, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Regs.get, Regs.set, extraNonvolatiles]
      all_goals (repeat' split) <;> exact ⟨rfl, rfl⟩
    · simp [observe, Quic.PTOPeriod.X86_64.observe, wordOnly, Size.bytes]

private theorem space_step (s : Cpu) (bytes : List UInt8) (i : Instr)
    (decoded : Quic.Space.X86_64.decode bytes = some i) (active : s.ms = none) :
    extraNonvolatiles (step i s) = extraNonvolatiles s ∧ wordOnly (Quic.Space.X86_64.observe s i) := by
  unfold Quic.Space.X86_64.decode at decoded
  split at decoded <;> simp only [Option.some.injEq, reduceCtorEq] at decoded
  all_goals subst i
  all_goals
    constructor
    · simp [step, Cpu.stopped, active, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.halt, Cpu.undefBit, imulrEncodable, Regs.get, Regs.set, extraNonvolatiles]
      all_goals (repeat' split) <;> exact ⟨rfl, rfl⟩
    · simp [Quic.Space.X86_64.observe, wordOnly, Size.bytes]

private theorem period_step (s : Cpu) (bytes : List UInt8) (i : Instr)
    (decoded : Quic.PTOPeriodUncapped.X86_64.decodeFull bytes = some i) (active : s.ms = none) :
    extraNonvolatiles (step i s) = extraNonvolatiles s ∧ wordOnly (Quic.PTOPeriod.X86_64.observe i s) := by
  change periodDecode bytes = some i at decoded
  unfold periodDecode at decoded
  split at decoded <;> simp only [Option.some.injEq, reduceCtorEq] at decoded
  all_goals subst i
  all_goals
    constructor
    · simp [step, Cpu.stopped, active, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Regs.get, Regs.set, extraNonvolatiles]
      all_goals (repeat' split) <;> exact ⟨rfl, rfl⟩
    · simp [Quic.PTOPeriod.X86_64.observe, wordOnly, Size.bytes]

private theorem timer {base : Val} {s t : Cpu} {trace : List Event} (run : Fetched base s trace t) :
    extraNonvolatiles t = extraNonvolatiles s ∧ ∀ e ∈ trace, wordOnly e := by
  induction run with
  | done => simp
  | next alive fetches rest ih =>
    have h := timer_step _ _ _ fetches alive
    exact ⟨ih.1.trans h.1, by simpa only [List.forall_mem_cons] using And.intro h.2 ih.2⟩

private theorem space {base : Val} {s t : Cpu} {trace : List Event}
    (run : Quic.Space.X86_64.Fetched base s trace t) :
    extraNonvolatiles t = extraNonvolatiles s ∧ ∀ e ∈ trace, wordOnly e := by
  induction run with
  | done => simp
  | next alive fetches rest ih =>
    have h := space_step _ _ _ fetches alive
    exact ⟨ih.1.trans h.1, by simpa only [List.forall_mem_cons] using And.intro h.2 ih.2⟩

private theorem period {base : Val} {s t : Cpu} {trace : List Event}
    (run : Quic.PTOPeriodUncapped.X86_64.FetchedFull base s trace t) :
    extraNonvolatiles t = extraNonvolatiles s ∧ ∀ e ∈ trace, wordOnly e := by
  induction run with
  | done => simp
  | next alive fetches rest ih =>
    have h := period_step _ _ _ fetches alive
    exact ⟨ih.1.trans h.1, by simpa only [List.forall_mem_cons] using And.intro h.2 ih.2⟩

theorem observation_equal : ObservationExpected := by
  intro base s trace t run
  induction run with
  | done => simp
  | timer body tail ih =>
    have h := timer body
    exact ⟨ih.1.trans h.1, by simpa only [List.forall_mem_append] using And.intro h.2 ih.2⟩
  | space body tail ih =>
    have h := space body
    exact ⟨ih.1.trans h.1, by simpa only [List.forall_mem_append] using And.intro h.2 ih.2⟩
  | period body tail ih =>
    have h := period body
    exact ⟨ih.1.trans h.1, by simpa only [List.forall_mem_append] using And.intro h.2 ih.2⟩

theorem observed_execution_equal : ObservedExecutionExpected := by
  intro base s r w x entry
  obtain ⟨trace, t, run, _, pc, live, sp, status, conn, bp, r12, r13, ambient, deadline, frame,
    ⟨before, suffix, timing⟩, _⟩ := execution_with_order base s r w x entry
  obtain ⟨extra, width⟩ := observation_equal base s trace t run
  exact ⟨before, t, suffix ▸ run, timing, pc, live, sp, status, conn, bp, r12, r13, extra, ambient,
    deadline, frame, suffix ▸ width⟩

end Quic.SetLossTimer.RFC9002.X86_64
