import Expected.QuicOnAckLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered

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
  | [0x48,0x83,0xec,0x78] => some ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x48,0x8b,0x1e] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | [0x48,0x8b,0x6e,0x08] => some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
  | [0x49,0x89,0xd4] => some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x4c,0x8b,0x6e,0x10] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x48,0x8b,0x4e,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 24}), 4⟩
  | [0x48,0x89,0x0c,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx), 4⟩
  | [0x48,0xc7,0x44,0x24,0x10,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩
  | [0x4d,0x85,0xed] => some ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
  | [0x0f,0x84,0x63,0x03,0x00,0x00] => some ⟨.jcc .e 867, 6⟩
  | [0x48,0x8b,0x43,0x48] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩
  | [0x25,0x00,0x00,0x04,0x00] => some ⟨.bin .and .d (.reg .rax) (.imm 262144), 5⟩
  | [0x48,0x89,0x44,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
  | [0x48,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | [0x48,0x89,0x74,0x24,0x60] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x60] => some ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x68] => some ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩
  | [0xe8,0xef,0xf1,0xff,0xff] => some ⟨.call (.rel (-3601)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x68] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩
  | [0x48,0x8d,0x04,0x03] => some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | [0x48,0x89,0x44,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x4c,0x24,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 8}), 5⟩
  | [0x48,0x8b,0x50,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 16}), 4⟩
  | [0x48,0x83,0xfa,0xff] => some ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩
  | [0x75,0x1f] => some ⟨.jcc .ne 31, 2⟩
  | [0x48,0x83,0xfd,0x01] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩
  | [0x75,0x1e] => some ⟨.jcc .ne 30, 2⟩
  | [0x48,0x83,0x7b,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | [0x75,0x17] => some ⟨.jcc .ne 23, 2⟩
  | [0x48,0xf7,0x43,0x48,0x08,0x00,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  | [0x75,0x0d] => some ⟨.jcc .ne 13, 2⟩
  | [0x48,0x83,0x4c,0x24,0x10,0x08] => some ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 8), 6⟩
  | [0xeb,0x05] => some ⟨.jmp (.rel 5), 2⟩
  | [0x48,0x39,0xd1] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0x76,0x04] => some ⟨.jcc .be 4, 2⟩
  | [0x48,0x89,0x48,0x10] => some ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩
  | [0x4c,0x8b,0x8b,0x90,0x08,0x00,0x00] => some ⟨.mov .q (.reg .r9) (.mem {base := some .rbx, disp := 2192}), 7⟩
  | [0x4d,0x85,0xc9] => some ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
  | [0x0f,0x84,0x84,0x00,0x00,0x00] => some ⟨.jcc .e 132, 6⟩
  | [0x48,0x8b,0x83,0x98,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩
  | [0x48,0xc1,0xe0,0x07] => some ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩
  | [0x4c,0x01,0xc8] => some ⟨.bin .add .q (.reg .rax) (.reg .r9), 3⟩
  | [0x4c,0x01,0xf8] => some ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x8b,0x78,0x10] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 16}), 4⟩
  | [0x48,0x8b,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rax}), 3⟩
  | [0x48,0x85,0xff] => some ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩
  | [0x74,0x64] => some ⟨.jcc .e 100, 2⟩
  | [0x48,0x8b,0x48,0x10] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 16}), 4⟩
  | [0x83,0xe1,0x03] => some ⟨.bin .and .d (.reg .rcx) (.imm 3), 3⟩
  | [0x48,0x39,0xe9] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rbp), 3⟩
  | [0x75,0x4f] => some ⟨.jcc .ne 79, 2⟩
  | [0x48,0x8b,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rax}), 3⟩
  | [0x45,0x31,0xc0] => some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  | [0x4d,0x39,0xe8] => some ⟨.bin .cmp .q (.reg .r8) (.reg .r13), 3⟩
  | [0x73,0x44] => some ⟨.jcc .ae 68, 2⟩
  | [0x4d,0x89,0xc1] => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | [0x49,0xc1,0xe1,0x04] => some ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩
  | [0x4d,0x01,0xe1] => some ⟨.bin .add .q (.reg .r9) (.reg .r12), 3⟩
  | [0x49,0xff,0xc0] => some ⟨.un .inc .q (.reg .r8), 3⟩
  | [0x49,0x3b,0x11] => some ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r9}), 3⟩
  | [0x72,0xe9] => some ⟨.jcc .b (-23), 2⟩
  | [0x49,0x3b,0x51,0x08] => some ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r9, disp := 8}), 4⟩
  | [0x77,0xe3] => some ⟨.jcc .a (-29), 2⟩
  | [0x8b,0x48,0x10] => some ⟨.mov .d (.reg .rcx) (.mem {base := some .rax, disp := 16}), 3⟩
  | [0x83,0xe1,0x0c] => some ⟨.bin .and .d (.reg .rcx) (.imm 12), 3⟩
  | [0x83,0xf9,0x08] => some ⟨.bin .cmp .d (.reg .rcx) (.imm 8), 3⟩
  | [0x75,0x1c] => some ⟨.jcc .ne 28, 2⟩
  | [0x48,0x83,0x4c,0x24,0x10,0x01] => some ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 6⟩
  | [0x49,0x3b,0x54,0x24,0x08] => some ⟨.bin .cmp .q (.reg .rdx) (.mem {base := some .r12, disp := 8}), 5⟩
  | [0x75,0x0f] => some ⟨.jcc .ne 15, 2⟩
  | [0x48,0x83,0x4c,0x24,0x10,0x04] => some ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 6⟩
  | [0x48,0x8b,0x48,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 8}), 4⟩
  | [0x48,0x89,0x4c,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩
  | [0x48,0x83,0x48,0x10,0x04] => some ⟨.bin .or .q (.mem {base := some .rax, disp := 16}) (.imm 4), 5⟩
  | [0x48,0x83,0xc0,0x18] => some ⟨.bin .add .q (.reg .rax) (.imm 24), 4⟩
  | [0x48,0xff,0xcf] => some ⟨.un .dec .q (.reg .rdi), 3⟩
  | [0xeb,0x97] => some ⟨.jmp (.rel (-105)), 2⟩
  | [0x48,0xc7,0x44,0x24,0x08,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩
  | [0x48,0x8b,0x7c,0x24,0x08] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x3b,0xbb,0xa8,0x08,0x00,0x00] => some ⟨.bin .cmp .q (.reg .rdi) (.mem {base := some .rbx, disp := 2216}), 7⟩
  | [0x0f,0x83,0xda,0x00,0x00,0x00] => some ⟨.jcc .ae 218, 6⟩
  | [0x48,0x89,0x7c,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x74,0x24,0x50] => some ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x58] => some ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
  | [0xe8,0x64,0xf8,0xff,0xff] => some ⟨.call (.rel (-1948)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x58] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
  | [0x48,0xff,0x44,0x24,0x08] => some ⟨.un .inc .q (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0xf7,0xc1,0x00,0x00,0x00,0x01] => some ⟨.bin .test .q (.reg .rcx) (.imm 16777216), 7⟩
  | [0x74,0xbd] => some ⟨.jcc .e (-67), 2⟩
  | [0x48,0x89,0xca] => some ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
  | [0x48,0xc1,0xea,0x10] => some ⟨.shift .shr .q (.reg .rdx) (.imm8 16), 4⟩
  | [0x81,0xe2,0xff,0x00,0x00,0x00] => some ⟨.bin .and .d (.reg .rdx) (.imm 255), 6⟩
  | [0x48,0x39,0xea] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩
  | [0x75,0xab] => some ⟨.jcc .ne (-85), 2⟩
  | [0x73,0xa0] => some ⟨.jcc .ae (-96), 2⟩
  | [0x4d,0x8b,0x11] => some ⟨.mov .q (.reg .r10) (.mem {base := some .r9}), 3⟩
  | [0x4d,0x8b,0x59,0x08] => some ⟨.mov .q (.reg .r11) (.mem {base := some .r9, disp := 8}), 4⟩
  | [0x4c,0x39,0xd2] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .r10), 3⟩
  | [0x72,0xe2] => some ⟨.jcc .b (-30), 2⟩
  | [0x4c,0x39,0xda] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩
  | [0x77,0xdd] => some ⟨.jcc .a (-35), 2⟩
  | [0x49,0x89,0xc9] => some ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩
  | [0x49,0xc1,0xe9,0x18] => some ⟨.shift .shr .q (.reg .r9) (.imm8 24), 4⟩
  | [0x41,0xf6,0xc1,0x02] => some ⟨.bin .test .b (.reg .r9) (.imm 2), 4⟩
  | [0x74,0x06] => some ⟨.jcc .e 6, 2⟩
  | [0x48,0x83,0x4c,0x24,0x10,0x02] => some ⟨.bin .or .q (.mem {base := some .rsp, disp := 16}) (.imm 2), 6⟩
  | [0x4c,0x8b,0x48,0x08] => some ⟨.mov .q (.reg .r9) (.mem {base := some .rax, disp := 8}), 4⟩
  | [0x4c,0x89,0x4c,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r9), 5⟩
  | [0x48,0xf7,0xc1,0x00,0x00,0x00,0x04] => some ⟨.bin .test .q (.reg .rcx) (.imm 67108864), 7⟩
  | [0x74,0x08] => some ⟨.jcc .e 8, 2⟩
  | [0x48,0x81,0x48,0x10,0x00,0x00,0x00,0x08] => some ⟨.bin .or .q (.mem {base := some .rax, disp := 16}) (.imm 134217728), 8⟩
  | [0x48,0x89,0xd9] => some ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩
  | [0x4c,0x29,0xf9] => some ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩
  | [0x4c,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x89,0x4c,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩
  | [0x48,0x89,0x44,0x24,0x58] => some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩
  | [0x48,0xc7,0x44,0x24,0x60,0x01,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 1), 9⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0xe8,0x26,0xf9,0xff,0xff] => some ⟨.call (.rel (-1754)), 5⟩
  | [0xe9,0x14,0xff,0xff,0xff] => some ⟨.jmp (.rel (-236)), 5⟩
  | [0x48,0x83,0x7c,0x24,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩
  | [0x0f,0x84,0x64,0x01,0x00,0x00] => some ⟨.jcc .e 356, 6⟩
  | [0x48,0x8b,0x44,0x24,0x10] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x83,0xe0,0x06] => some ⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩
  | [0x83,0xf8,0x06] => some ⟨.bin .cmp .d (.reg .rax) (.imm 6), 3⟩
  | [0x75,0x43] => some ⟨.jcc .ne 67, 2⟩
  | [0x49,0x8b,0x87,0xd0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 208}), 7⟩
  | [0x48,0x83,0xf8,0xff] => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | [0x74,0x36] => some ⟨.jcc .e 54, 2⟩
  | [0x48,0x2b,0x44,0x24,0x20] => some ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x72,0x2f] => some ⟨.jcc .b 47, 2⟩
  | [0x48,0x89,0x44,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xfd,0x02] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  | [0x75,0x04] => some ⟨.jcc .ne 4, 2⟩
  | [0x48,0x8b,0x04,0x24] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | [0x48,0x89,0x44,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
  | [0x48,0x8d,0x74,0x24,0x30] => some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x38] => some ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩
  | [0x49,0x8d,0x8f,0xd0,0x00,0x00,0x00] => some ⟨.lea .q .rcx {base := some .r15, disp := 208}, 7⟩
  | [0xe8,0x25,0x01,0x00,0x00] => some ⟨.call (.rel 293), 5⟩
  | [0x48,0xf7,0x44,0x24,0x10,0x01,0x00,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩
  | [0x0f,0x84,0xf6,0x00,0x00,0x00] => some ⟨.jcc .e 246, 6⟩
  | [0x48,0x89,0xd8] => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x48,0x89,0x44,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
  | [0x48,0x89,0x6c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩
  | [0x48,0x8d,0x74,0x24,0x28] => some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0xe9,0x01,0x00,0x00] => some ⟨.call (.rel 489), 5⟩
  | [0x73,0x67] => some ⟨.jcc .ae 103, 2⟩
  | [0xe8,0xeb,0xf6,0xff,0xff] => some ⟨.call (.rel (-2325)), 5⟩
  | [0x48,0xf7,0xc1,0x00,0x00,0x00,0x08] => some ⟨.bin .test .q (.reg .rcx) (.imm 134217728), 7⟩
  | [0x74,0xc1] => some ⟨.jcc .e (-63), 2⟩
  | [0x48,0x81,0x60,0x10,0xff,0xff,0xff,0xf7] => some ⟨.bin .and .q (.mem {base := some .rax, disp := 16}) (.imm (-134217729)), 8⟩
  | [0x48,0x8b,0x78,0x08] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rax, disp := 8}), 4⟩
  | [0x0f,0xb7,0xf1] => some ⟨.movx .zero .d .w .rsi (.reg .rcx), 3⟩
  | [0x48,0x89,0x7c,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdi), 5⟩
  | [0x48,0x89,0x74,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩
  | [0x48,0x8d,0xbb,0xb8,0x08,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbx, disp := 2232}, 7⟩
  | [0x48,0x8d,0x54,0x24,0x30] => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | [0x48,0x8d,0x4c,0x24,0x40] => some ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩
  | [0xe8,0x3d,0x04,0x00,0x00] => some ⟨.call (.rel 1085), 5⟩
  | [0xeb,0x8b] => some ⟨.jmp (.rel (-117)), 2⟩
  | [0x48,0x8d,0xbb,0x98,0x08,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩
  | [0x48,0x8b,0xb3,0x90,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩
  | [0x4c,0x01,0xfe] => some ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩
  | [0xe8,0x15,0xf9,0xff,0xff] => some ⟨.call (.rel (-1771)), 5⟩
  | [0x75,0x33] => some ⟨.jcc .ne 51, 2⟩
  | [0x75,0x29] => some ⟨.jcc .ne 41, 2⟩
  | [0xbe,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
  | [0xe8,0xdb,0xee,0xff,0xff] => some ⟨.call (.rel (-4389)), 5⟩
  | [0x48,0x83,0x78,0x10,0xff] => some ⟨.bin .cmp .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 5⟩
  | [0x74,0x0b] => some ⟨.jcc .e 11, 2⟩
  | [0x48,0xc7,0x83,0xf8,0x08,0x00,0x00,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 2296}) (.imm 0), 11⟩
  | [0x49,0x8d,0xb7,0xd0,0x00,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
  | [0xe8,0x81,0x04,0x00,0x00] => some ⟨.call (.rel 1153), 5⟩
  | [0x48,0x83,0xc4,0x78] => some ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩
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
    | .un .inc size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.OnAck.X86_64
