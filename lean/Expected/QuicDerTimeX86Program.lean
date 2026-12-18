import Expected.QuicDerTimeLinked
import Expected.QuicHeapFreeX86

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DerTime.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x83,0xec,0x48] => some ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩
  | [0x48,0x89,0x54,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩
  | [0x4c,0x8b,0x2e] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi}), 3⟩
  | [0x48,0x8b,0x46,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩
  | [0x48,0x8b,0x56,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x48,0x8d,0x1c,0x07] => some ⟨.lea .q .rbx {base := some .rdi, index := some .rax}, 4⟩
  | [0x48,0x29,0xc2] => some ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩
  | [0x49,0x83,0xfd,0x17] => some ⟨.bin .cmp .q (.reg .r13) (.imm 23), 4⟩
  | [0x74,0x1b] => some ⟨.jcc .e 27, 2⟩
  | [0x49,0x83,0xfd,0x18] => some ⟨.bin .cmp .q (.reg .r13) (.imm 24), 4⟩
  | [0x0f,0x85,0xd6,0x01,0x00,0x00] => some ⟨.jcc .ne 470, 6⟩
  | [0x48,0x83,0xfa,0x0f] => some ⟨.bin .cmp .q (.reg .rdx) (.imm 15), 4⟩
  | [0x0f,0x85,0xcc,0x01,0x00,0x00] => some ⟨.jcc .ne 460, 6⟩
  | [0xbd,0x04,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rbp) (.imm 4), 5⟩
  | [0xeb,0x0f] => some ⟨.jmp (.rel 15), 2⟩
  | [0x48,0x83,0xfa,0x0d] => some ⟨.bin .cmp .q (.reg .rdx) (.imm 13), 4⟩
  | [0x0f,0x85,0xbb,0x01,0x00,0x00] => some ⟨.jcc .ne 443, 6⟩
  | [0xbd,0x02,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rbp) (.imm 2), 5⟩
  | [0x80,0x7c,0x13,0xff,0x5a] => some ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .rdx, disp := (-1)}) (.imm 90), 5⟩
  | [0x0f,0x85,0xab,0x01,0x00,0x00] => some ⟨.jcc .ne 427, 6⟩
  | [0x4c,0x8d,0x64,0x24,0x10] => some ⟨.lea .q .r12 {base := some .rsp, disp := 16}, 5⟩
  | [0x66,0x8b,0x03] => some ⟨.mov .w (.reg .rax) (.mem {base := some .rbx}), 3⟩
  | [0x66,0x89,0x44,0x24,0x08] => some ⟨.mov .w (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | [0x48,0x83,0xfd,0x04] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 4), 4⟩
  | [0x75,0x09] => some ⟨.jcc .ne 9, 2⟩
  | [0x66,0x8b,0x43,0x02] => some ⟨.mov .w (.reg .rax) (.mem {base := some .rbx, disp := 2}), 4⟩
  | [0x66,0x89,0x44,0x24,0x0a] => some ⟨.mov .w (.mem {base := some .rsp, disp := 10}) (.reg .rax), 5⟩
  | [0x48,0x89,0x2c,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbp), 4⟩
  | [0x48,0x8d,0x7c,0x24,0x08] => some ⟨.lea .q .rdi {base := some .rsp, disp := 8}, 5⟩
  | [0x48,0x89,0xe6] => some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | [0x4c,0x89,0xe2] => some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  | [0xe8,0x30,0xff,0xff,0xff] => some ⟨.call (.rel (-208)), 5⟩
  | [0x48,0x01,0xeb] => some ⟨.bin .add .q (.reg .rbx) (.reg .rbp), 3⟩
  | [0x49,0x83,0xc4,0x08] => some ⟨.bin .add .q (.reg .r12) (.imm 8), 4⟩
  | [0x48,0x8d,0x44,0x24,0x40] => some ⟨.lea .q .rax {base := some .rsp, disp := 64}, 5⟩
  | [0x49,0x39,0xc4] => some ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩
  | [0x75,0xbf] => some ⟨.jcc .ne (-65), 2⟩
  | [0x48,0x8b,0x6c,0x24,0x10] => some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x48,0x83,0xfd,0xff] => some ⟨.bin .cmp .q (.reg .rbp) (.imm (-1)), 4⟩
  | [0x0f,0x84,0x56,0x01,0x00,0x00] => some ⟨.jcc .e 342, 6⟩
  | [0x75,0x11] => some ⟨.jcc .ne 17, 2⟩
  | [0x48,0x83,0xfd,0x32] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 50), 4⟩
  | [0x73,0x04] => some ⟨.jcc .ae 4, 2⟩
  | [0x48,0x83,0xc5,0x64] => some ⟨.bin .add .q (.reg .rbp) (.imm 100), 4⟩
  | [0x48,0x81,0xc5,0x6c,0x07,0x00,0x00] => some ⟨.bin .add .q (.reg .rbp) (.imm 1900), 7⟩
  | [0x48,0x85,0xed] => some ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩
  | [0x0f,0x84,0x36,0x01,0x00,0x00] => some ⟨.jcc .e 310, 6⟩
  | [0x4c,0x8b,0x64,0x24,0x18] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x4c,0x8b,0x6c,0x24,0x20] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x49,0x8d,0x44,0x24,0xff] => some ⟨.lea .q .rax {base := some .r12, disp := (-1)}, 5⟩
  | [0x48,0x83,0xf8,0x0b] => some ⟨.bin .cmp .q (.reg .rax) (.imm 11), 4⟩
  | [0x0f,0x87,0x1d,0x01,0x00,0x00] => some ⟨.jcc .a 285, 6⟩
  | [0x4d,0x85,0xed] => some ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
  | [0x0f,0x84,0x14,0x01,0x00,0x00] => some ⟨.jcc .e 276, 6⟩
  | [0x49,0x83,0xfc,0x02] => some ⟨.bin .cmp .q (.reg .r12) (.imm 2), 4⟩
  | [0x74,0x12] => some ⟨.jcc .e 18, 2⟩
  | [0x4c,0x89,0xe0] => some ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
  | [0x48,0xc1,0xe8,0x03] => some ⟨.shift .shr .q (.reg .rax) (.imm8 3), 4⟩
  | [0x4c,0x31,0xe0] => some ⟨.bin .xor .q (.reg .rax) (.reg .r12), 3⟩
  | [0x83,0xe0,0x01] => some ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩
  | [0x83,0xc0,0x1e] => some ⟨.bin .add .d (.reg .rax) (.imm 30), 3⟩
  | [0xeb,0x22] => some ⟨.jmp (.rel 34), 2⟩
  | [0x48,0x89,0xe8] => some ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
  | [0x31,0xd2] => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | [0xb9,0x64,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 100), 5⟩
  | [0x48,0xf7,0xf1] => some ⟨.muldiv .div .q (.reg .rcx), 3⟩
  | [0x48,0x85,0xd2] => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | [0x48,0x0f,0x45,0xc5] => some ⟨.cmov .ne .q .rax (.reg .rbp), 4⟩
  | [0xa9,0x03,0x00,0x00,0x00] => some ⟨.bin .test .d (.reg .rax) (.imm 3), 5⟩
  | [0x0f,0x94,0xc0] => some ⟨.setcc .e (.reg .rax), 3⟩
  | [0x0f,0xb6,0xc0] => some ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
  | [0x83,0xc0,0x1c] => some ⟨.bin .add .d (.reg .rax) (.imm 28), 3⟩
  | [0x49,0x39,0xc5] => some ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩
  | [0x0f,0x87,0xd1,0x00,0x00,0x00] => some ⟨.jcc .a 209, 6⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x48,0x8b,0x54,0x24,0x30] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0x48,0x8b,0x4c,0x24,0x38] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x83,0xf8,0x17] => some ⟨.bin .cmp .q (.reg .rax) (.imm 23), 4⟩
  | [0x0f,0x87,0xb8,0x00,0x00,0x00] => some ⟨.jcc .a 184, 6⟩
  | [0x48,0x83,0xfa,0x3b] => some ⟨.bin .cmp .q (.reg .rdx) (.imm 59), 4⟩
  | [0x0f,0x87,0xae,0x00,0x00,0x00] => some ⟨.jcc .a 174, 6⟩
  | [0x48,0x83,0xf9,0x3b] => some ⟨.bin .cmp .q (.reg .rcx) (.imm 59), 4⟩
  | [0x0f,0x87,0xa4,0x00,0x00,0x00] => some ⟨.jcc .a 164, 6⟩
  | [0x48,0x69,0xc0,0x10,0x0e,0x00,0x00] => some ⟨.imulr .q .rax (.reg .rax) (some 3600), 7⟩
  | [0x48,0x6b,0xd2,0x3c] => some ⟨.imulr .q .rdx (.reg .rdx) (some 60), 4⟩
  | [0x48,0x01,0xd0] => some ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩
  | [0x48,0x01,0xc8] => some ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x77,0x03] => some ⟨.jcc .a 3, 2⟩
  | [0x48,0xff,0xcd] => some ⟨.un .dec .q (.reg .rbp), 3⟩
  | [0xb9,0x90,0x01,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 400), 5⟩
  | [0x49,0x89,0xc0] => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | [0x49,0x89,0xd1] => some ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩
  | [0x49,0x8d,0x44,0x24,0x09] => some ⟨.lea .q .rax {base := some .r12, disp := 9}, 5⟩
  | [0xb9,0x0c,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 12), 5⟩
  | [0x48,0x69,0xc2,0x99,0x00,0x00,0x00] => some ⟨.imulr .q .rax (.reg .rdx) (some 153), 7⟩
  | [0x48,0x83,0xc0,0x02] => some ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩
  | [0xb9,0x05,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 5), 5⟩
  | [0x4c,0x01,0xe8] => some ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩
  | [0x48,0xff,0xc8] => some ⟨.un .dec .q (.reg .rax), 3⟩
  | [0x49,0x89,0xc2] => some ⟨.mov .q (.reg .r10) (.reg .rax), 3⟩
  | [0x4d,0x69,0xd9,0x6d,0x01,0x00,0x00] => some ⟨.imulr .q .r11 (.reg .r9) (some 365), 7⟩
  | [0x4c,0x89,0xc8] => some ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩
  | [0x48,0xc1,0xe8,0x02] => some ⟨.shift .shr .q (.reg .rax) (.imm8 2), 4⟩
  | [0x49,0x01,0xc3] => some ⟨.bin .add .q (.reg .r11) (.reg .rax), 3⟩
  | [0x49,0x29,0xc3] => some ⟨.bin .sub .q (.reg .r11) (.reg .rax), 3⟩
  | [0x4d,0x01,0xd3] => some ⟨.bin .add .q (.reg .r11) (.reg .r10), 3⟩
  | [0x49,0x69,0xc0,0xb1,0x3a,0x02,0x00] => some ⟨.imulr .q .rax (.reg .r8) (some 146097), 7⟩
  | [0x4c,0x01,0xd8] => some ⟨.bin .add .q (.reg .rax) (.reg .r11), 3⟩
  | [0x48,0x2d,0x6c,0xfa,0x0a,0x00] => some ⟨.bin .sub .q (.reg .rax) (.imm 719468), 6⟩
  | [0x48,0x69,0xc0,0x80,0x51,0x01,0x00] => some ⟨.imulr .q .rax (.reg .rax) (some 86400), 7⟩
  | [0x48,0x03,0x04,0x24] => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | [0xb9,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩
  | [0xeb,0x04] => some ⟨.jmp (.rel 4), 2⟩
  | [0x31,0xc9] => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x8b,0x54,0x24,0x40] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x89,0x0a] => some ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩
  | [0x48,0x89,0x42,0x08] => some ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .rax), 4⟩
  | [0x48,0x83,0xc4,0x48] => some ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | _ => none

def width (off : Nat) : Nat :=
  (((x86Sites ++ [x86Image.length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))

def observe (s : Cpu) (i : Instr) : Event :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  ⟨s.rip,i.len,match i.op with
    | .call _ | .push .q _ => [(.write,s.regs.rsp-8,8)]
    | .jmp (.indirect (.mem ea)) => [(.read,ea.addr s nr,8)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .add size (.mem ea) _ =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.DerTime.X86_64
