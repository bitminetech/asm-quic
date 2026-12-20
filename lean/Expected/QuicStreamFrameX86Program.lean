import Expected.QuicStreamFrameLinked
import Expected.QuicHeapFreeX86

namespace Quic.StreamFrame.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFrame.Registered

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
  | [0x48,0x81,0xec,0x88,0x00,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf5] => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | [0x49,0x89,0xd5] => some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩
  | [0x48,0x89,0xcb] => some ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩
  | [0x4d,0x89,0xc4] => some ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩
  | [0x4d,0x89,0xce] => some ⟨.mov .q (.reg .r14) (.reg .r9), 3⟩
  | [0x48,0xc7,0x44,0x24,0x70,0x01,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.imm 1), 9⟩
  | [0x49,0x8b,0x7d,0x20] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .r13, disp := 32}), 4⟩
  | [0x4c,0x01,0xff] => some ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x48,0x8d,0x73,0x28] => some ⟨.lea .q .rsi {base := some .rbx, disp := 40}, 4⟩
  | [0x49,0x8d,0x55,0x28] => some ⟨.lea .q .rdx {base := some .r13, disp := 40}, 4⟩
  | [0x48,0x8d,0x4c,0x24,0x70] => some ⟨.lea .q .rcx {base := some .rsp, disp := 112}, 5⟩
  | [0x4c,0x8d,0x44,0x24,0x78] => some ⟨.lea .q .r8 {base := some .rsp, disp := 120}, 5⟩
  | [0xe8,0xd6,0xeb,0xff,0xff] => some ⟨.call (.rel (-5162)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x78] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 120}), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x0f,0x84,0x87,0x01,0x00,0x00] => some ⟨.jcc .e 391, 6⟩
  | [0x49,0x8b,0x45,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r13}), 4⟩
  | [0x48,0xc1,0xe8,0x30] => some ⟨.shift .shr .q (.reg .rax) (.imm8 48), 4⟩
  | [0x0f,0x85,0x8f,0x01,0x00,0x00] => some ⟨.jcc .ne 399, 6⟩
  | [0x49,0x8b,0x45,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 8}), 4⟩
  | [0x49,0x0b,0x45,0x10] => some ⟨.bin .or .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩
  | [0x0f,0x84,0x6b,0x01,0x00,0x00] => some ⟨.jcc .e 363, 6⟩
  | [0x48,0xc7,0x04,0x24,0x08,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp}) (.imm 8), 8⟩
  | [0x48,0x8d,0x7d,0x20] => some ⟨.lea .q .rdi {base := some .rbp, disp := 32}, 4⟩
  | [0x48,0x89,0xe6] => some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | [0x48,0x8d,0x54,0x24,0x08] => some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  | [0xe8,0x33,0xf1,0xfe,0xff] => some ⟨.call (.rel (-69325)), 5⟩
  | [0x85,0xc0] => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | [0x0f,0x85,0x60,0x01,0x00,0x00] => some ⟨.jcc .ne 352, 6⟩
  | [0x4c,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | [0x48,0x8d,0x54,0x24,0x18] => some ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩
  | [0xe8,0x1b,0xf1,0xfe,0xff] => some ⟨.call (.rel (-69349)), 5⟩
  | [0x0f,0x85,0x48,0x01,0x00,0x00] => some ⟨.jcc .ne 328, 6⟩
  | [0x48,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x03,0x44,0x24,0x18] => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x83,0xc0,0x03] => some ⟨.bin .add .q (.reg .rax) (.imm 3), 4⟩
  | [0x49,0x8b,0x4d,0x30] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 48}), 4⟩
  | [0x48,0x29,0xc1] => some ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
  | [0x0f,0x82,0x26,0x01,0x00,0x00] => some ⟨.jcc .b 294, 6⟩
  | [0x49,0x8b,0x55,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 16}), 4⟩
  | [0x49,0x8b,0x75,0x08] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .r13, disp := 8}), 4⟩
  | [0x48,0x39,0xd1] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0x73,0x0e] => some ⟨.jcc .ae 14, 2⟩
  | [0x48,0x85,0xc9] => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | [0x0f,0x84,0x10,0x01,0x00,0x00] => some ⟨.jcc .e 272, 6⟩
  | [0x48,0x89,0xca] => some ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
  | [0x31,0xf6] => some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
  | [0x48,0x89,0x74,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩
  | [0x48,0x89,0x54,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩
  | [0x48,0x8d,0x0c,0x10] => some ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
  | [0x48,0x89,0x4c,0x24,0x78] => some ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rcx), 5⟩
  | [0x49,0x8b,0x4d,0x38] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r13, disp := 56}), 4⟩
  | [0x48,0x01,0xc8] => some ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩
  | [0x48,0x89,0x44,0x24,0x70] => some ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩
  | [0x49,0x03,0x4d,0x30] => some ⟨.bin .add .q (.reg .rcx) (.mem {base := some .r13, disp := 48}), 4⟩
  | [0x48,0x89,0x4c,0x24,0x68] => some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rcx), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x28] => some ⟨.lea .q .rdi {base := some .rsp, disp := 40}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x30] => some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
  | [0xe8,0x16,0xf1,0xfe,0xff] => some ⟨.call (.rel (-69354)), 5⟩
  | [0x48,0x89,0x44,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x48,0x89,0x44,0x24,0x58] => some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x07] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15}), 3⟩
  | [0x48,0x89,0x44,0x24,0x60] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rax), 5⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x4c,0x89,0xfe] => some ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩
  | [0x48,0x8d,0x54,0x24,0x50] => some ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
  | [0x48,0x8d,0x4c,0x24,0x60] => some ⟨.lea .q .rcx {base := some .rsp, disp := 96}, 5⟩
  | [0x4d,0x89,0xe0] => some ⟨.mov .q (.reg .r8) (.reg .r12), 3⟩
  | [0xe8,0xf3,0x00,0x00,0x00] => some ⟨.call (.rel 243), 5⟩
  | [0x0f,0x85,0x9f,0x00,0x00,0x00] => some ⟨.jcc .ne 159, 6⟩
  | [0x8b,0x44,0x24,0x38] => some ⟨.mov .d (.reg .rax) (.mem {base := some .rsp, disp := 56}), 4⟩
  | [0x83,0xc8,0x0e] => some ⟨.bin .or .d (.reg .rax) (.imm 14), 3⟩
  | [0x49,0x8b,0x7d,0x38] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .r13, disp := 56}), 4⟩
  | [0x4c,0x01,0xe7] => some ⟨.bin .add .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x88,0x07] => some ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩
  | [0x48,0xff,0xc7] => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | [0x48,0x8d,0x74,0x24,0x10] => some ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | [0x48,0x8b,0x4c,0x24,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8b,0x4c,0x24,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x8a,0x44,0x24,0x30] => some ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 48}), 4⟩
  | [0x8a,0x44,0x24,0x31] => some ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 49}), 4⟩
  | [0x88,0x47,0x01] => some ⟨.mov .b (.mem {base := some .rdi, disp := 1}) (.reg .rax), 3⟩
  | [0xc6,0x44,0x24,0x40,0x02] => some ⟨.mov .b (.mem {base := some .rsp, disp := 64}) (.imm 2), 5⟩
  | [0x8a,0x44,0x24,0x38] => some ⟨.mov .b (.reg .rax) (.mem {base := some .rsp, disp := 56}), 4⟩
  | [0x88,0x44,0x24,0x41] => some ⟨.mov .b (.mem {base := some .rsp, disp := 65}) (.reg .rax), 4⟩
  | [0x8b,0x55,0x00] => some ⟨.mov .d (.reg .rdx) (.mem {base := some .rbp}), 3⟩
  | [0x66,0x89,0x54,0x24,0x42] => some ⟨.mov .w (.mem {base := some .rsp, disp := 66}) (.reg .rdx), 5⟩
  | [0x41,0x8b,0x45,0x18] => some ⟨.mov .d (.reg .rax) (.mem {base := some .r13, disp := 24}), 4⟩
  | [0x89,0x44,0x24,0x44] => some ⟨.mov .d (.mem {base := some .rsp, disp := 68}) (.reg .rax), 4⟩
  | [0x48,0xc1,0xe0,0x30] => some ⟨.shift .shl .q (.reg .rax) (.imm8 48), 4⟩
  | [0x49,0x0b,0x45,0x00] => some ⟨.bin .or .q (.reg .rax) (.mem {base := some .r13}), 4⟩
  | [0x48,0x89,0x44,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x74,0x24,0x40] => some ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
  | [0xe8,0x16,0xeb,0xff,0xff] => some ⟨.call (.rel (-5354)), 5⟩
  | [0x48,0x8d,0x7b,0x28] => some ⟨.lea .q .rdi {base := some .rbx, disp := 40}, 4⟩
  | [0xe8,0xfd,0xea,0xff,0xff] => some ⟨.call (.rel (-5379)), 5⟩
  | [0x48,0x8b,0x54,0x24,0x78] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 120}), 5⟩
  | [0xeb,0x04] => some ⟨.jmp (.rel 4), 2⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x31,0xd2] => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | [0x49,0x89,0x06] => some ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩
  | [0x49,0x89,0x56,0x08] => some ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .rdx), 4⟩
  | [0xeb,0x0c] => some ⟨.jmp (.rel 12), 2⟩
  | [0xb8,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | [0xeb,0x05] => some ⟨.jmp (.rel 5), 2⟩
  | [0xb8,0x02,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | [0x48,0x81,0xc4,0x88,0x00,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩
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
    | .bin .add size (.mem ea) _ | .bin .or size (.mem ea) _
    | .un .dec size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.StreamFrame.X86_64
