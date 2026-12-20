import Expected.QuicAppFramesLinked
import Expected.QuicHeapFreeX86

namespace Quic.AppFrames.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered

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
  | [0x49,0x89,0xd6] => some ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩
  | [0x4c,0x89,0x44,0x24,0x60] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r8), 5⟩
  | [0x4c,0x8b,0x66,0x18] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 24}), 4⟩
  | [0x49,0x01,0xcc] => some ⟨.bin .add .q (.reg .r12) (.reg .rcx), 3⟩
  | [0x4c,0x89,0x64,0x24,0x68] => some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r12), 5⟩
  | [0x4c,0x8b,0x6e,0x10] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x4d,0x01,0xe5] => some ⟨.bin .add .q (.reg .r13) (.reg .r12), 3⟩
  | [0x48,0x8b,0x46,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩
  | [0x48,0x89,0x44,0x24,0x70] => some ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x1e] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | [0x48,0xc7,0x44,0x24,0x08,0x08,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 8), 9⟩
  | [0x48,0xf7,0x43,0x48,0x40,0x00,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 64), 8⟩
  | [0x74,0x68] => some ⟨.jcc .e 104, 2⟩
  | [0x4d,0x39,0xec] => some ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
  | [0x73,0x63] => some ⟨.jcc .ae 99, 2⟩
  | [0x48,0xc7,0x44,0x24,0x30,0x01,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 1), 9⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x49,0x8d,0x76,0x28] => some ⟨.lea .q .rsi {base := some .r14, disp := 40}, 4⟩
  | [0x48,0x8d,0x54,0x24,0x70] => some ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩
  | [0x48,0x8d,0x4c,0x24,0x30] => some ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩
  | [0x4c,0x8d,0x44,0x24,0x38] => some ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
  | [0xe8,0xf9,0xf5,0xff,0xff] => some ⟨.call (.rel (-2567)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x38] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x74,0x35] => some ⟨.jcc .e 53, 2⟩
  | [0x41,0xc6,0x04,0x24,0x1e] => some ⟨.mov .b (.mem {base := some .r12}) (.imm 30), 5⟩
  | [0x49,0xff,0xc4] => some ⟨.un .inc .q (.reg .r12), 3⟩
  | [0x48,0x83,0x63,0x48,0xbf] => some ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-65)), 5⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x06,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 6), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩
  | [0x4c,0x89,0xf7] => some ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0x83,0xf6,0xff,0xff] => some ⟨.call (.rel (-2429)), 5⟩
  | [0x49,0x8d,0x7e,0x28] => some ⟨.lea .q .rdi {base := some .r14, disp := 40}, 4⟩
  | [0xe8,0x6a,0xf6,0xff,0xff] => some ⟨.call (.rel (-2454)), 5⟩
  | [0x48,0xf7,0x43,0x48,0x00,0x40,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 16384), 8⟩
  | [0x74,0x60] => some ⟨.jcc .e 96, 2⟩
  | [0x4c,0x89,0xe8] => some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | [0x4c,0x29,0xe0] => some ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
  | [0x48,0x83,0xf8,0x09] => some ⟨.bin .cmp .q (.reg .rax) (.imm 9), 4⟩
  | [0x72,0x54] => some ⟨.jcc .b 84, 2⟩
  | [0x48,0xc7,0x44,0x24,0x30,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 9⟩
  | [0xe8,0x80,0xf5,0xff,0xff] => some ⟨.call (.rel (-2688)), 5⟩
  | [0x74,0x26] => some ⟨.jcc .e 38, 2⟩
  | [0x41,0xc6,0x04,0x24,0x1b] => some ⟨.mov .b (.mem {base := some .r12}) (.imm 27), 5⟩
  | [0x48,0x8b,0x83,0x48,0x09,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2376}), 7⟩
  | [0x49,0x89,0x44,0x24,0x01] => some ⟨.mov .q (.mem {base := some .r12, disp := 1}) (.reg .rax), 5⟩
  | [0x49,0x83,0xc4,0x09] => some ⟨.bin .add .q (.reg .r12) (.imm 9), 4⟩
  | [0x48,0x81,0x63,0x48,0xff,0xbf,0xff,0xff] => some ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-16385)), 8⟩
  | [0xe8,0x00,0xf6,0xff,0xff] => some ⟨.call (.rel (-2560)), 5⟩
  | [0x48,0x8b,0x83,0xe0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 224}), 7⟩
  | [0x48,0x89,0x44,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
  | [0x48,0x83,0xf8,0xff] => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | [0x0f,0x84,0xaf,0x00,0x00,0x00] => some ⟨.jcc .e 175, 6⟩
  | [0x0f,0x82,0x9f,0x00,0x00,0x00] => some ⟨.jcc .b 159, 6⟩
  | [0xe8,0x06,0xf5,0xff,0xff] => some ⟨.call (.rel (-2810)), 5⟩
  | [0x74,0x71] => some ⟨.jcc .e 113, 2⟩
  | [0x41,0xc6,0x04,0x24,0x19] => some ⟨.mov .b (.mem {base := some .r12}) (.imm 25), 5⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x48,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
  | [0x48,0x8d,0x74,0x24,0x08] => some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x10] => some ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
  | [0xe8,0x77,0xfa,0xfe,0xff] => some ⟨.call (.rel (-66953)), 5⟩
  | [0x85,0xc0] => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | [0x74,0x02] => some ⟨.jcc .e 2, 2⟩
  | [0x0f,0x0b] => some ⟨.ud2, 2⟩
  | [0x4c,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x48,0x8d,0x74,0x24,0x18] => some ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
  | [0x48,0x8b,0x4c,0x24,0x10] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x49,0x89,0xfc] => some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
  | [0x48,0xc7,0x83,0xe0,0x00,0x00,0x00,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.mem {base := some .rbx, disp := 224}) (.imm (-1)), 11⟩
  | [0x48,0x8b,0x4c,0x24,0x40] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x09,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 9), 9⟩
  | [0x48,0x89,0x4c,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩
  | [0xe8,0x54,0xf5,0xff,0xff] => some ⟨.call (.rel (-2732)), 5⟩
  | [0xe8,0x3b,0xf5,0xff,0xff] => some ⟨.call (.rel (-2757)), 5⟩
  | [0x48,0xf7,0x43,0x48,0x80,0x00,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 128), 8⟩
  | [0x0f,0x84,0xab,0x00,0x00,0x00] => some ⟨.jcc .e 171, 6⟩
  | [0x0f,0x82,0x9b,0x00,0x00,0x00] => some ⟨.jcc .b 155, 6⟩
  | [0xe8,0x49,0xf4,0xff,0xff] => some ⟨.call (.rel (-2999)), 5⟩
  | [0x74,0x6d] => some ⟨.jcc .e 109, 2⟩
  | [0x41,0xc6,0x04,0x24,0x10] => some ⟨.mov .b (.mem {base := some .r12}) (.imm 16), 5⟩
  | [0x48,0x8b,0x83,0x50,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2128}), 7⟩
  | [0xe8,0xba,0xf9,0xfe,0xff] => some ⟨.call (.rel (-67142)), 5⟩
  | [0x48,0x81,0x63,0x48,0x7f,0xff,0xff,0xff] => some ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-129)), 8⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x03,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 3), 9⟩
  | [0xe8,0x9b,0xf4,0xff,0xff] => some ⟨.call (.rel (-2917)), 5⟩
  | [0xe8,0x82,0xf4,0xff,0xff] => some ⟨.call (.rel (-2942)), 5⟩
  | [0x48,0xf7,0x43,0x48,0x00,0x01,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 256), 8⟩
  | [0xe8,0x90,0xf3,0xff,0xff] => some ⟨.call (.rel (-3184)), 5⟩
  | [0x41,0xc6,0x04,0x24,0x12] => some ⟨.mov .b (.mem {base := some .r12}) (.imm 18), 5⟩
  | [0x48,0x8b,0x83,0x78,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2168}), 7⟩
  | [0xe8,0x01,0xf9,0xfe,0xff] => some ⟨.call (.rel (-67327)), 5⟩
  | [0x48,0x81,0x63,0x48,0xff,0xfe,0xff,0xff] => some ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-257)), 8⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x05,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 5), 9⟩
  | [0xe8,0xe2,0xf3,0xff,0xff] => some ⟨.call (.rel (-3102)), 5⟩
  | [0xe8,0xc9,0xf3,0xff,0xff] => some ⟨.call (.rel (-3127)), 5⟩
  | [0x48,0x8b,0x83,0x88,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩
  | [0x48,0x8b,0x7c,0x24,0x40] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x83,0xff,0xff] => some ⟨.bin .cmp .q (.reg .rdi) (.imm (-1)), 4⟩
  | [0x0f,0x84,0x8d,0x00,0x00,0x00] => some ⟨.jcc .e 141, 6⟩
  | [0x48,0x89,0x7c,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩
  | [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
  | [0x48,0x8d,0x74,0x24,0x50] => some ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x58] => some ⟨.lea .q .rdx {base := some .rsp, disp := 88}, 5⟩
  | [0xe8,0x03,0xf8,0xfe,0xff] => some ⟨.call (.rel (-67581)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x58] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
  | [0x49,0x8d,0x04,0x07] => some ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩
  | [0x48,0x8b,0x48,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩
  | [0x48,0x89,0x4c,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩
  | [0x48,0x83,0x78,0x20,0xff] => some ⟨.bin .cmp .q (.mem {base := some .rax, disp := 32}) (.imm (-1)), 5⟩
  | [0x74,0xbd] => some ⟨.jcc .e (-67), 2⟩
  | [0x4c,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x89,0x44,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | [0x48,0x89,0xd8] => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x48,0x89,0x44,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x44,0x24,0x70] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 112}), 5⟩
  | [0x48,0x89,0x44,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x4c,0x89,0xe0] => some ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
  | [0x83,0xe0,0x07] => some ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩
  | [0x48,0x89,0x44,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x4c,0x89,0xf2] => some ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
  | [0x4c,0x89,0xe1] => some ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
  | [0x48,0x83,0xe1,0xf8] => some ⟨.bin .and .q (.reg .rcx) (.imm (-8)), 4⟩
  | [0x4c,0x8d,0x44,0x24,0x30] => some ⟨.lea .q .r8 {base := some .rsp, disp := 48}, 5⟩
  | [0xe8,0x7b,0x00,0x00,0x00] => some ⟨.call (.rel 123), 5⟩
  | [0x4c,0x03,0x64,0x24,0x30] => some ⟨.bin .add .q (.reg .r12) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0xe9,0x64,0xff,0xff,0xff] => some ⟨.jmp (.rel (-156)), 5⟩
  | [0x4c,0x2b,0x64,0x24,0x68] => some ⟨.bin .sub .q (.reg .r12) (.mem {base := some .rsp, disp := 104}), 5⟩
  | [0x48,0x8b,0x44,0x24,0x60] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 96}), 5⟩
  | [0x4c,0x89,0x20] => some ⟨.mov .q (.mem {base := some .rax}) (.reg .r12), 3⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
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
    | .un .dec size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.AppFrames.X86_64
