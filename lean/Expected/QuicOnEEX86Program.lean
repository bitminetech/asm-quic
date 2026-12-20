import Expected.QuicOnEELinked
import Expected.QuicHeapFreeX86

namespace Quic.OnEE.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnEE.Registered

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
  | [0x48,0x83,0xec,0x58] => some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | [0x49,0x89,0xf5] => some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
  | [0x48,0xc7,0x04,0x24,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩
  | [0x48,0x89,0xf1] => some ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0x48,0x29,0xf9] => some ⟨.bin .sub .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x0f,0x82,0xff,0x01,0x00,0x00] => some ⟨.jcc .b 511, 6⟩
  | [0x48,0x83,0xf9,0x02] => some ⟨.bin .cmp .q (.reg .rcx) (.imm 2), 4⟩
  | [0x0f,0x82,0xf5,0x01,0x00,0x00] => some ⟨.jcc .b 501, 6⟩
  | [0x48,0x89,0x7c,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩
  | [0x48,0x89,0x74,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩
  | [0x8a,0x07] => some ⟨.mov .b (.reg .rax) (.mem {base := some .rdi}), 2⟩
  | [0x88,0x44,0x24,0x20] => some ⟨.mov .b (.mem {base := some .rsp, disp := 32}) (.reg .rax), 4⟩
  | [0x8a,0x47,0x01] => some ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, disp := 1}), 3⟩
  | [0x88,0x44,0x24,0x21] => some ⟨.mov .b (.mem {base := some .rsp, disp := 33}) (.reg .rax), 4⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x02,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 2), 9⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x28] => some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x30] => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | [0xe8,0x9d,0xda,0xff,0xff] => some ⟨.call (.rel (-9571)), 5⟩
  | [0x48,0x8b,0x7c,0x24,0x38] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x8b,0x74,0x24,0x40] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x0f,0x85,0xae,0x01,0x00,0x00] => some ⟨.jcc .ne 430, 6⟩
  | [0x48,0x8d,0x47,0x02] => some ⟨.lea .q .rax {base := some .rdi, disp := 2}, 4⟩
  | [0x48,0x8b,0x54,0x24,0x30] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0x4c,0x89,0xe9] => some ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
  | [0x48,0x29,0xc1] => some ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
  | [0x48,0x39,0xd1] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0x0f,0x85,0x96,0x01,0x00,0x00] => some ⟨.jcc .ne 406, 6⟩
  | [0x49,0x89,0xc4] => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | [0x4d,0x39,0xec] => some ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
  | [0x0f,0x83,0x6d,0x01,0x00,0x00] => some ⟨.jcc .ae 365, 6⟩
  | [0x4c,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x4c,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | [0x0f,0x82,0x78,0x01,0x00,0x00] => some ⟨.jcc .b 376, 6⟩
  | [0x0f,0x82,0x6e,0x01,0x00,0x00] => some ⟨.jcc .b 366, 6⟩
  | [0xe8,0x16,0xda,0xff,0xff] => some ⟨.call (.rel (-9706)), 5⟩
  | [0x0f,0x85,0x27,0x01,0x00,0x00] => some ⟨.jcc .ne 295, 6⟩
  | [0x48,0x89,0x54,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx), 5⟩
  | [0x48,0x89,0xc7] => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | [0x0f,0x82,0x07,0x01,0x00,0x00] => some ⟨.jcc .b 263, 6⟩
  | [0x0f,0x82,0xfd,0x00,0x00,0x00] => some ⟨.jcc .b 253, 6⟩
  | [0xe8,0xa5,0xd9,0xff,0xff] => some ⟨.call (.rel (-9819)), 5⟩
  | [0x0f,0x85,0xb6,0x00,0x00,0x00] => some ⟨.jcc .ne 182, 6⟩
  | [0x48,0x39,0xca] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
  | [0x0f,0x87,0x9e,0x00,0x00,0x00] => some ⟨.jcc .a 158, 6⟩
  | [0x48,0x8d,0x0c,0x10] => some ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
  | [0x49,0x89,0xcc] => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | [0x48,0x83,0x7c,0x24,0x08,0x10] => some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 16), 6⟩
  | [0x75,0x4c] => some ⟨.jcc .ne 76, 2⟩
  | [0x48,0x83,0xfa,0x09] => some ⟨.bin .cmp .q (.reg .rdx) (.imm 9), 4⟩
  | [0x0f,0x85,0x8c,0x00,0x00,0x00] => some ⟨.jcc .ne 140, 6⟩
  | [0x48,0x89,0x54,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0x48,0x89,0xc6] => some ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩
  | [0x49,0x8d,0xbe,0x58,0x1f,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r14, disp := 8024}, 7⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0x87,0x00,0x00,0x00] => some ⟨.call (.rel 135), 5⟩
  | [0x48,0x83,0x7c,0x24,0x28,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 6⟩
  | [0x74,0x5a] => some ⟨.jcc .e 90, 2⟩
  | [0xf6,0x04,0x24,0x01] => some ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 1), 4⟩
  | [0x75,0x4d] => some ⟨.jcc .ne 77, 2⟩
  | [0x48,0x83,0x0c,0x24,0x01] => some ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 1), 5⟩
  | [0xe9,0xb0,0xfe,0xff,0xff] => some ⟨.jmp (.rel (-336)), 5⟩
  | [0x48,0x83,0x7c,0x24,0x08,0x39] => some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 57), 6⟩
  | [0x0f,0x85,0xa4,0xfe,0xff,0xff] => some ⟨.jcc .ne (-348), 6⟩
  | [0xf6,0x04,0x24,0x02] => some ⟨.bin .test .b (.mem {base := some .rsp}) (.imm 2), 4⟩
  | [0x75,0x31] => some ⟨.jcc .ne 49, 2⟩
  | [0x48,0x89,0x44,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
  | [0x48,0x89,0x4c,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩
  | [0x48,0x83,0x0c,0x24,0x02] => some ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 2), 5⟩
  | [0xe9,0x8a,0xfe,0xff,0xff] => some ⟨.jmp (.rel (-374)), 5⟩
  | [0x74,0x1e] => some ⟨.jcc .e 30, 2⟩
  | [0x74,0x1f] => some ⟨.jcc .e 31, 2⟩
  | [0x48,0x8b,0x7c,0x24,0x10] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x48,0x8b,0x74,0x24,0x18] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0xe8,0x1e,0xeb,0xff,0xff] => some ⟨.call (.rel (-5346)), 5⟩
  | [0xeb,0x13] => some ⟨.jmp (.rel 19), 2⟩
  | [0xb8,0x32,0x01,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 306), 5⟩
  | [0xeb,0x0c] => some ⟨.jmp (.rel 12), 2⟩
  | [0xb8,0x78,0x01,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 376), 5⟩
  | [0xeb,0x05] => some ⟨.jmp (.rel 5), 2⟩
  | [0xb8,0x6d,0x01,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 365), 5⟩
  | [0x48,0x83,0xc4,0x58] => some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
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

end Quic.OnEE.X86_64
