import Expected.QuicOnLossTimerLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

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
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x48,0x8b,0x1e] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | [0x49,0x83,0xcc,0xff] => some ⟨.bin .or .q (.reg .r12) (.imm (-1)), 4⟩
  | [0x31,0xed] => some ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
  | [0x48,0x89,0x6c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x30] => some ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x38] => some ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩
  | [0xe8,0x3f,0xe8,0xff,0xff] => some ⟨.call (.rel (-6081)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x38] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x8d,0x04,0x03] => some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | [0x48,0x8b,0x48,0x38] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩
  | [0x4c,0x39,0xe1] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
  | [0x73,0x06] => some ⟨.jcc .ae 6, 2⟩
  | [0x49,0x89,0xcc] => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | [0x49,0x89,0xed] => some ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩
  | [0x48,0xff,0xc5] => some ⟨.un .inc .q (.reg .rbp), 3⟩
  | [0x48,0x83,0xfd,0x03] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩
  | [0x72,0xcb] => some ⟨.jcc .b (-53), 2⟩
  | [0x49,0x83,0xfc,0xff] => some ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  | [0x74,0x47] => some ⟨.jcc .e 71, 2⟩
  | [0x48,0x89,0xd8] => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x4c,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x4c,0x89,0x6c,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r13), 5⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0x4b,0xfa,0xff,0xff] => some ⟨.call (.rel (-1461)), 5⟩
  | [0x48,0x8d,0xbb,0x98,0x08,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩
  | [0x48,0x8b,0xb3,0x90,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩
  | [0x4c,0x01,0xfe] => some ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩
  | [0xe8,0xf5,0xf1,0xff,0xff] => some ⟨.call (.rel (-3595)), 5⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x49,0x8d,0xb7,0xd0,0x00,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
  | [0xe8,0xa6,0xfd,0xff,0xff] => some ⟨.call (.rel (-602)), 5⟩
  | [0xe9,0x61,0x01,0x00,0x00] => some ⟨.jmp (.rel 353), 5⟩
  | [0x49,0xc7,0xc5,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.reg .r13) (.imm (-1)), 7⟩
  | [0x48,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | [0x48,0x89,0x74,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩
  | [0xe8,0xb1,0xe7,0xff,0xff] => some ⟨.call (.rel (-6223)), 5⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x48,0x83,0xb8,0xe8,0x01,0x00,0x00,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rax, disp := 488}) (.imm 0), 8⟩
  | [0x74,0x5f] => some ⟨.jcc .e 95, 2⟩
  | [0x48,0x83,0xfd,0x02] => some ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  | [0x75,0x0a] => some ⟨.jcc .ne 10, 2⟩
  | [0x48,0xf7,0x43,0x48,0x08,0x00,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  | [0x74,0x4f] => some ⟨.jcc .e 79, 2⟩
  | [0x48,0x89,0x74,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0xb0,0xe8,0xff,0xff] => some ⟨.call (.rel (-5968)), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x75,0x07] => some ⟨.jcc .ne 7, 2⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0xeb,0x07] => some ⟨.jmp (.rel 7), 2⟩
  | [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | [0x48,0x8b,0x0c,0x24] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
  | [0x48,0x03,0x41,0x40] => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 64}), 4⟩
  | [0x72,0x06] => some ⟨.jcc .b 6, 2⟩
  | [0x48,0x83,0xf8,0xff] => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | [0x48,0xc7,0xc0,0xfe,0xff,0xff,0xff] => some ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩
  | [0x4c,0x39,0xe0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩
  | [0x49,0x89,0xc4] => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | [0x0f,0x82,0x66,0xff,0xff,0xff] => some ⟨.jcc .b (-154), 6⟩
  | [0x49,0x83,0xfd,0xff] => some ⟨.bin .cmp .q (.reg .r13) (.imm (-1)), 4⟩
  | [0x75,0x3b] => some ⟨.jcc .ne 59, 2⟩
  | [0x41,0xbd,0x00,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r13) (.imm 0), 6⟩
  | [0xbe,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
  | [0xe8,0x09,0xe7,0xff,0xff] => some ⟨.call (.rel (-6391)), 5⟩
  | [0x48,0x8b,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩
  | [0xf6,0xc1,0x02] => some ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩
  | [0x74,0x0b] => some ⟨.jcc .e 11, 2⟩
  | [0xf6,0xc1,0x04] => some ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩
  | [0x75,0x06] => some ⟨.jcc .ne 6, 2⟩
  | [0x41,0xbd,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r13) (.imm 1), 6⟩
  | [0x4c,0x89,0x6c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩
  | [0xe8,0xd9,0xe6,0xff,0xff] => some ⟨.call (.rel (-6439)), 5⟩
  | [0x48,0x83,0x08,0x08] => some ⟨.bin .or .q (.mem {base := some .rax}) (.imm 8), 4⟩
  | [0x49,0x83,0xfd,0x02] => some ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩
  | [0x74,0x32] => some ⟨.jcc .e 50, 2⟩
  | [0x48,0x8d,0x54,0x24,0x30] => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | [0xe8,0x40,0x00,0x00,0x00] => some ⟨.call (.rel 64), 5⟩
  | [0x48,0x8b,0x44,0x24,0x30] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0x48,0x89,0x81,0x80,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rcx, disp := 384}) (.reg .rax), 7⟩
  | [0x48,0x83,0xbb,0xf8,0x08,0x00,0x00,0xff] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2296}) (.imm (-1)), 8⟩
  | [0x74,0x07] => some ⟨.jcc .e 7, 2⟩
  | [0x48,0xff,0x83,0xf8,0x08,0x00,0x00] => some ⟨.un .inc .q (.mem {base := some .rbx, disp := 2296}), 7⟩
  | [0xe8,0x40,0xfc,0xff,0xff] => some ⟨.call (.rel (-960)), 5⟩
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
    | .movx _ _ size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .add size (.mem ea) _ | .bin .or size (.mem ea) _
    | .un .inc size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.OnLossTimer.X86_64
