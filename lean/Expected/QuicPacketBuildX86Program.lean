import Expected.QuicPacketBuildLinked
import Expected.QuicHeapFreeX86

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered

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
  | [0x4c,0x8b,0x66,0x10] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x49,0x89,0xd5] => some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩
  | [0x49,0x89,0xce] => some ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
  | [0x48,0x89,0x6c,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rbp), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x50] => some ⟨.lea .q .rdi {base := some .rsp, disp := 80}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x58] => some ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩
  | [0xe8,0x47,0x9d,0xff,0xff] => some ⟨.call (.rel (-25273)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x58] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 88}), 5⟩
  | [0x48,0x8d,0x04,0x03] => some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | [0x48,0x89,0x44,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | [0x4c,0x89,0xf7] => some ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
  | [0xbe,0xa0,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 160), 5⟩
  | [0x48,0x89,0x74,0x24,0x60] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rsi), 5⟩
  | [0x48,0x8d,0x74,0x24,0x60] => some ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩
  | [0xe8,0x72,0x00,0xff,0xff] => some ⟨.call (.rel (-65422)), 5⟩
  | [0x4d,0x89,0x26] => some ⟨.mov .q (.mem {base := some .r14}) (.reg .r12), 3⟩
  | [0x4d,0x01,0xec] => some ⟨.bin .add .q (.reg .r12) (.reg .r13), 3⟩
  | [0x49,0x89,0x6e,0x20] => some ⟨.mov .q (.mem {base := some .r14, disp := 32}) (.reg .rbp), 4⟩
  | [0x48,0x8b,0x4c,0x24,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x8b,0x49,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 8}), 4⟩
  | [0x49,0x89,0x4e,0x18] => some ⟨.mov .q (.mem {base := some .r14, disp := 24}) (.reg .rcx), 4⟩
  | [0x4c,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x48,0x83,0xfd,0x02] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  | [0x0f,0x84,0x03,0x01,0x00,0x00] => some ⟨.jcc .e 259, 6⟩
  | [0xb8,0xc3,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 195), 5⟩
  | [0x48,0x83,0xfd,0x01] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 1), 4⟩
  | [0x75,0x05] => some ⟨.jcc .ne 5, 2⟩
  | [0xb8,0xe3,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 227), 5⟩
  | [0x88,0x07] => some ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩
  | [0xc7,0x47,0x01,0x00,0x00,0x00,0x01] => some ⟨.mov .d (.mem {base := some .rdi, disp := 1}) (.imm 16777216), 7⟩
  | [0x48,0x8b,0x53,0x68] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 104}), 4⟩
  | [0x88,0x57,0x05] => some ⟨.mov .b (.mem {base := some .rdi, disp := 5}) (.reg .rdx), 3⟩
  | [0x48,0x83,0xc7,0x06] => some ⟨.bin .add .q (.reg .rdi) (.imm 6), 4⟩
  | [0x48,0x8d,0x73,0x70] => some ⟨.lea .q .rsi {base := some .rbx, disp := 112}, 4⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0xc6,0x00,0x08] => some ⟨.mov .b (.mem {base := some .rax}) (.imm 8), 3⟩
  | [0x48,0x8b,0x4b,0x60] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 96}), 4⟩
  | [0x48,0x89,0x48,0x01] => some ⟨.mov .q (.mem {base := some .rax, disp := 1}) (.reg .rcx), 4⟩
  | [0x48,0x83,0xc0,0x09] => some ⟨.bin .add .q (.reg .rax) (.imm 9), 4⟩
  | [0x48,0x89,0x44,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | [0x48,0x83,0xfd,0x00] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 0), 4⟩
  | [0x0f,0x85,0x9b,0x00,0x00,0x00] => some ⟨.jcc .ne 155, 6⟩
  | [0x31,0xf6] => some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
  | [0x48,0x83,0x7b,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | [0x75,0x07] => some ⟨.jcc .ne 7, 2⟩
  | [0x48,0x8b,0xb3,0x50,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 336}), 7⟩
  | [0x49,0x8d,0x8d,0x98,0x04,0x00,0x00] => some ⟨.lea .q .rcx {base := some .r13, disp := 1176}, 7⟩
  | [0x48,0x29,0xc1] => some ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
  | [0x48,0x39,0xce] => some ⟨.bin .cmp .q (.reg .rsi) (.reg .rcx), 3⟩
  | [0x0f,0x87,0x23,0x01,0x00,0x00] => some ⟨.jcc .a 291, 6⟩
  | [0x48,0x89,0x74,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩
  | [0x48,0x89,0xc7] => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | [0x48,0x89,0x74,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x08,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 8), 9⟩
  | [0x48,0x89,0x7c,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x28] => some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x30] => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | [0xe8,0x1e,0x07,0xff,0xff] => some ⟨.call (.rel (-63714)), 5⟩
  | [0x85,0xc0] => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | [0x74,0x02] => some ⟨.jcc .e 2, 2⟩
  | [0x0f,0x0b] => some ⟨.ud2, 2⟩
  | [0x48,0x8b,0x7c,0x24,0x40] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x8d,0x74,0x24,0x38] => some ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩
  | [0x48,0x8b,0x54,0x24,0x30] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0x48,0x83,0x7c,0x24,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩
  | [0x74,0x1f] => some ⟨.jcc .e 31, 2⟩
  | [0x48,0x8b,0xb3,0x48,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 328}), 7⟩
  | [0x4c,0x01,0xfe] => some ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩
  | [0x48,0x8b,0x54,0x24,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x48,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x89,0xc1] => some ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
  | [0x4c,0x29,0xe9] => some ⟨.bin .sub .q (.reg .rcx) (.reg .r13), 3⟩
  | [0x49,0x89,0x4e,0x38] => some ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rcx), 4⟩
  | [0x48,0x83,0xc0,0x02] => some ⟨.bin .add .q (.reg .rax) (.imm 2), 4⟩
  | [0xeb,0x27] => some ⟨.jmp (.rel 39), 2⟩
  | [0x48,0x8b,0x83,0xc8,0x07,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1992}), 7⟩
  | [0xc1,0xe0,0x02] => some ⟨.shift .shl .d (.reg .rax) (.imm8 2), 3⟩
  | [0x83,0xc8,0x43] => some ⟨.bin .or .d (.reg .rax) (.imm 67), 3⟩
  | [0x48,0xff,0xc7] => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | [0x49,0x8b,0x46,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 24}), 4⟩
  | [0x0f,0xc8] => some ⟨.bswap .d .rax, 2⟩
  | [0x48,0x8b,0x54,0x24,0x08] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x89,0x02] => some ⟨.mov .d (.mem {base := some .rdx}) (.reg .rax), 2⟩
  | [0x48,0x83,0xc2,0x04] => some ⟨.bin .add .q (.reg .rdx) (.imm 4), 4⟩
  | [0x48,0x89,0xd0] => some ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
  | [0x4c,0x29,0xe0] => some ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
  | [0x49,0x89,0x46,0x08] => some ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .rax), 4⟩
  | [0x4c,0x89,0xe9] => some ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
  | [0x48,0x29,0xca] => some ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩
  | [0x48,0x89,0x54,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdx), 5⟩
  | [0x48,0x89,0xd8] => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x4c,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x44,0x24,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x89,0x44,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x4c,0x89,0xf2] => some ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
  | [0x4c,0x8d,0x44,0x24,0x38] => some ⟨.lea .q .r8 {base := some .rsp, disp := 56}, 5⟩
  | [0xe8,0x91,0x01,0x00,0x00] => some ⟨.call (.rel 401), 5⟩
  | [0x48,0x8b,0x44,0x24,0x38] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x74,0x0d] => some ⟨.jcc .e 13, 2⟩
  | [0x49,0x89,0x46,0x10] => some ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .rax), 4⟩
  | [0x48,0xff,0x41,0x08] => some ⟨.un .inc .q (.mem {base := some .rcx, disp := 8}), 4⟩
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
    | .un .inc size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.PacketBuild.X86_64
