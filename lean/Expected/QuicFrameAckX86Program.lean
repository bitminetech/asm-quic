import Expected.QuicFrameAckLinked
import Expected.QuicHeapFreeX86

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameAck.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x81,0xec,0xa8,0x00,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 168), 7⟩
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x49,0x89,0xce] => some ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
  | [0x48,0x8b,0x1e] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | [0x4c,0x8b,0x6e,0x08] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 8}), 4⟩
  | [0x48,0x8b,0x46,0x10] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x49,0x89,0x46,0x60] => some ⟨.mov .q (.mem {base := some .r14, disp := 96}) (.reg .rax), 4⟩
  | [0x49,0xc7,0x46,0x68,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r14, disp := 104}) (.imm 0), 8⟩
  | [0x4c,0x8b,0x66,0x20] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 32}), 4⟩
  | [0x49,0x01,0xd4] => some ⟨.bin .add .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x4c,0x89,0x84,0x24,0x90,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.reg .r8), 8⟩
  | [0x48,0x89,0x94,0x24,0x98,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 152}) (.reg .rdx), 8⟩
  | [0x49,0x8d,0x86,0x80,0x00,0x00,0x00] => some ⟨.lea .q .rax {base := some .r14, disp := 128}, 7⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x48,0x89,0xd7] => some ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩
  | [0x48,0x83,0xc6,0x18] => some ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩
  | [0x49,0x8d,0x56,0x40] => some ⟨.lea .q .rdx {base := some .r14, disp := 64}, 4⟩
  | [0xe8,0xad,0xfe,0xff,0xff] => some ⟨.call (.rel (-339)), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x0f,0x85,0x7f,0x02,0x00,0x00] => some ⟨.jcc .ne 639, 6⟩
  | [0x48,0x8b,0xac,0x24,0x98,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsp, disp := 152}), 8⟩
  | [0x49,0x03,0x6e,0x58] => some ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r14, disp := 88}), 4⟩
  | [0x4c,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | [0x48,0x89,0x74,0x24,0x60] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x60] => some ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x68] => some ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩
  | [0xe8,0xe1,0xaf,0xff,0xff] => some ⟨.call (.rel (-20511)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x68] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩
  | [0x48,0x8d,0x04,0x03] => some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | [0x49,0x8b,0x4e,0x40] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r14, disp := 64}), 4⟩
  | [0x48,0x3b,0x48,0x08] => some ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rax, disp := 8}), 4⟩
  | [0x0f,0x83,0x33,0x02,0x00,0x00] => some ⟨.jcc .ae 563, 6⟩
  | [0x49,0x8b,0x46,0x50] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 80}), 4⟩
  | [0x48,0x89,0x44,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x46,0x48] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 72}), 4⟩
  | [0x48,0x8b,0x8b,0x28,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2088}), 7⟩
  | [0x49,0x89,0xc0] => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | [0x48,0xd3,0xe0] => some ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | [0x49,0x89,0xc1] => some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
  | [0x49,0xd3,0xe9] => some ⟨.shift .shr .q (.reg .r9) .cl, 3⟩
  | [0x4d,0x39,0xc1] => some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
  | [0x49,0xc7,0xc1,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.reg .r9) (.imm (-1)), 7⟩
  | [0x49,0x0f,0x45,0xc1] => some ⟨.cmov .ne .q .rax (.reg .r9), 4⟩
  | [0x49,0x89,0x46,0x58] => some ⟨.mov .q (.mem {base := some .r14, disp := 88}) (.reg .rax), 4⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x4c,0x89,0xe6] => some ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
  | [0x48,0x39,0xf7] => some ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩
  | [0x73,0x67] => some ⟨.jcc .ae 103, 2⟩
  | [0x48,0x89,0x7c,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
  | [0x48,0x89,0x74,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
  | [0x49,0x89,0xf0] => some ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩
  | [0x49,0x29,0xf8] => some ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩
  | [0xb9,0x08,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩
  | [0x49,0x39,0xc8] => some ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩
  | [0x4c,0x0f,0x47,0xc1] => some ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩
  | [0x4c,0x89,0x44,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩
  | [0x45,0x31,0xc9] => some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
  | [0x42,0x8a,0x04,0x0f] => some ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩
  | [0x42,0x88,0x44,0x0c,0x20] => some ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩
  | [0x49,0xff,0xc1] => some ⟨.un .inc .q (.reg .r9), 3⟩
  | [0x72,0xef] => some ⟨.jcc .b (-17), 2⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x28] => some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x30] => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | [0xe8,0x94,0x1a,0xff,0xff] => some ⟨.call (.rel (-58732)), 5⟩
  | [0x48,0x8b,0x7c,0x24,0x40] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x8b,0x74,0x24,0x48] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩
  | [0x75,0x0f] => some ⟨.jcc .ne 15, 2⟩
  | [0x48,0x8b,0x44,0x24,0x30] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0x48,0x01,0xf8] => some ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x8b,0x54,0x24,0x38] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0xeb,0x04] => some ⟨.jmp (.rel 4), 2⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x31,0xd2] => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | [0x0f,0x84,0x94,0x01,0x00,0x00] => some ⟨.jcc .e 404, 6⟩
  | [0x48,0x89,0xc5] => some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
  | [0x48,0x39,0xd1] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0x0f,0x82,0x6b,0x01,0x00,0x00] => some ⟨.jcc .b 363, 6⟩
  | [0x49,0x89,0xc8] => some ⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩
  | [0x49,0x29,0xd0] => some ⟨.bin .sub .q (.reg .r8) (.reg .rdx), 3⟩
  | [0x4c,0x89,0x44,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r8), 5⟩
  | [0x48,0x8b,0x04,0x24] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | [0x4c,0x89,0x00] => some ⟨.mov .q (.mem {base := some .rax}) (.reg .r8), 3⟩
  | [0x48,0x89,0x48,0x08] => some ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩
  | [0x48,0xc7,0x44,0x24,0x18,0x01,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 1), 9⟩
  | [0x48,0x83,0x7c,0x24,0x08,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩
  | [0x0f,0x84,0xd0,0x00,0x00,0x00] => some ⟨.jcc .e 208, 6⟩
  | [0x73,0x55] => some ⟨.jcc .ae 85, 2⟩
  | [0x48,0x89,0x7c,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩
  | [0xb9,0x10,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 16), 5⟩
  | [0x4c,0x89,0x44,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r8), 5⟩
  | [0x48,0x8d,0x74,0x24,0x30] => some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x38] => some ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩
  | [0xe8,0x4f,0xfc,0xff,0xff] => some ⟨.call (.rel (-945)), 5⟩
  | [0x75,0x0c] => some ⟨.jcc .ne 12, 2⟩
  | [0x48,0x8b,0x44,0x24,0x48] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩
  | [0x48,0x03,0x44,0x24,0x50] => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
  | [0xeb,0x02] => some ⟨.jmp (.rel 2), 2⟩
  | [0x0f,0x84,0xee,0x00,0x00,0x00] => some ⟨.jcc .e 238, 6⟩
  | [0x48,0x8b,0x4c,0x24,0x38] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x8b,0x54,0x24,0x40] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x83,0xc1,0x02] => some ⟨.bin .add .q (.reg .rcx) (.imm 2), 4⟩
  | [0x4c,0x8b,0x44,0x24,0x10] => some ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x0f,0x82,0xb6,0x00,0x00,0x00] => some ⟨.jcc .b 182, 6⟩
  | [0x49,0x29,0xc8] => some ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩
  | [0x49,0x39,0xd0] => some ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
  | [0x0f,0x82,0xaa,0x00,0x00,0x00] => some ⟨.jcc .b 170, 6⟩
  | [0x4d,0x89,0xc1] => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | [0x49,0x29,0xd1] => some ⟨.bin .sub .q (.reg .r9) (.reg .rdx), 3⟩
  | [0x4c,0x89,0x4c,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r9), 5⟩
  | [0x48,0x8b,0x44,0x24,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x3d,0xfb,0x02,0x00,0x00] => some ⟨.bin .cmp .q (.reg .rax) (.imm 763), 6⟩
  | [0x0f,0x83,0x8e,0x00,0x00,0x00] => some ⟨.jcc .ae 142, 6⟩
  | [0x48,0xc1,0xe0,0x04] => some ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩
  | [0x48,0x03,0x04,0x24] => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | [0x4c,0x89,0x08] => some ⟨.mov .q (.mem {base := some .rax}) (.reg .r9), 3⟩
  | [0x4c,0x89,0x40,0x08] => some ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .r8), 4⟩
  | [0x48,0xff,0x44,0x24,0x18] => some ⟨.un .inc .q (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0xff,0x4c,0x24,0x08] => some ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0xe9,0x24,0xff,0xff,0xff] => some ⟨.jmp (.rel (-220)), 5⟩
  | [0x49,0x83,0x7e,0x60,0x03] => some ⟨.bin .cmp .q (.mem {base := some .r14, disp := 96}) (.imm 3), 5⟩
  | [0x75,0x36] => some ⟨.jcc .ne 54, 2⟩
  | [0x48,0x8b,0xbc,0x24,0x98,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 152}), 8⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x29,0xfd] => some ⟨.bin .sub .q (.reg .rbp) (.reg .rdi), 3⟩
  | [0x48,0x89,0x2e] => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rbp), 3⟩
  | [0x49,0x29,0xfc] => some ⟨.bin .sub .q (.reg .r12) (.reg .rdi), 3⟩
  | [0x4c,0x89,0x66,0x08] => some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r12), 4⟩
  | [0xe8,0x83,0xfc,0xff,0xff] => some ⟨.call (.rel (-893)), 5⟩
  | [0x75,0x59] => some ⟨.jcc .ne 89, 2⟩
  | [0x48,0x03,0x6c,0x24,0x48] => some ⟨.bin .add .q (.reg .rbp) (.mem {base := some .rsp, disp := 72}), 5⟩
  | [0x48,0x8d,0x74,0x24,0x70] => some ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩
  | [0x48,0x89,0xd8] => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x4c,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x89,0x06] => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | [0x4c,0x89,0x6e,0x08] => some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r13), 4⟩
  | [0x48,0x89,0x46,0x10] => some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
  | [0x49,0x8b,0x46,0x58] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 88}), 4⟩
  | [0x48,0x89,0x46,0x18] => some ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x48,0x8b,0x14,0x24] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
  | [0xe8,0x52,0xbb,0xff,0xff] => some ⟨.call (.rel (-17582)), 5⟩
  | [0xeb,0x0c] => some ⟨.jmp (.rel 12), 2⟩
  | [0xba,0x07,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩
  | [0xeb,0x05] => some ⟨.jmp (.rel 5), 2⟩
  | [0xba,0x0a,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 10), 5⟩
  | [0x48,0x89,0xe8] => some ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
  | [0x48,0x2b,0x84,0x24,0x98,0x00,0x00,0x00] => some ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 152}), 8⟩
  | [0xeb,0x07] => some ⟨.jmp (.rel 7), 2⟩
  | [0x48,0x8b,0x8c,0x24,0x90,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 144}), 8⟩
  | [0x48,0x89,0x01] => some ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩
  | [0x48,0x89,0x51,0x08] => some ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .rdx), 4⟩
  | [0x48,0x81,0xc4,0xa8,0x00,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 168), 7⟩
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
    | .movx _ _ size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .and size (.mem ea) _ | .bin .add size (.mem ea) _ | .bin .or size (.mem ea) _
    | .un .inc size (.mem ea) | .un .dec size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.FrameAck.X86_64
