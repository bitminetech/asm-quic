import Expected.QuicConnTellLinked
import Expected.QuicHeapFreeX86

namespace Quic.ConnTell.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered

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
  | [0x48,0x83,0xec,0x68] => some ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x48,0x8b,0x1e] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | [0x49,0x89,0xd4] => some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x49,0x89,0xce] => some ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
  | [0x48,0x8b,0x43,0x48] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩
  | [0x48,0xa9,0x02,0x00,0x00,0x00] => some ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩
  | [0x0f,0x84,0xee,0x00,0x00,0x00] => some ⟨.jcc .e 238, 6⟩
  | [0x48,0xa9,0x01,0x00,0x00,0x00] => some ⟨.bin .test .q (.reg .rax) (.imm 1), 6⟩
  | [0x0f,0x85,0xe2,0x00,0x00,0x00] => some ⟨.jcc .ne 226, 6⟩
  | [0x48,0x83,0x7b,0x08,0x02] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩
  | [0x0f,0x85,0xd7,0x00,0x00,0x00] => some ⟨.jcc .ne 215, 6⟩
  | [0x4c,0x89,0xf7] => some ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
  | [0x4c,0x89,0xe6] => some ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
  | [0x48,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0xec,0xdd,0xfe,0xff] => some ⟨.call (.rel (-74260)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x20] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x48,0x3d,0xd8,0x00,0x00,0x00] => some ⟨.bin .cmp .q (.reg .rax) (.imm 216), 6⟩
  | [0x0f,0x82,0x38,0x02,0x00,0x00] => some ⟨.jcc .b 568, 6⟩
  | [0xbf,0x03,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdi) (.imm 3), 5⟩
  | [0xbe,0xd8,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 216), 5⟩
  | [0x48,0x89,0x7c,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩
  | [0x48,0x89,0x74,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩
  | [0x48,0x8d,0x74,0x24,0x40] => some ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x50] => some ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩
  | [0xe8,0x55,0xdd,0xfe,0xff] => some ⟨.call (.rel (-74411)), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x0f,0x85,0x09,0x02,0x00,0x00] => some ⟨.jcc .ne 521, 6⟩
  | [0x48,0x8b,0x44,0x24,0x50] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩
  | [0x4c,0x01,0xf0] => some ⟨.bin .add .q (.reg .rax) (.reg .r14), 3⟩
  | [0x48,0x89,0xc5] => some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x48,0x89,0xde] => some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x55,0x10] => some ⟨.lea .q .rdx {base := some .rbp, disp := 16}, 4⟩
  | [0xe8,0x22,0xdf,0xfe,0xff] => some ⟨.call (.rel (-73950)), 5⟩
  | [0x48,0x8b,0x43,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 24}), 4⟩
  | [0x48,0x89,0x45,0x18] => some ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x43,0x10] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}), 4⟩
  | [0x48,0x83,0xf0,0x01] => some ⟨.bin .xor .q (.reg .rax) (.imm 1), 4⟩
  | [0x48,0x89,0x45,0x20] => some ⟨.mov .q (.mem {base := some .rbp, disp := 32}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x43,0x20] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 32}), 4⟩
  | [0x48,0x89,0x45,0x28] => some ⟨.mov .q (.mem {base := some .rbp, disp := 40}) (.reg .rax), 4⟩
  | [0x48,0x8d,0x7d,0x30] => some ⟨.lea .q .rdi {base := some .rbp, disp := 48}, 4⟩
  | [0x48,0x8d,0x73,0x28] => some ⟨.lea .q .rsi {base := some .rbx, disp := 40}, 4⟩
  | [0xba,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | [0x48,0x89,0x54,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩
  | [0xe8,0xea,0xd8,0xfe,0xff] => some ⟨.call (.rel (-75542)), 5⟩
  | [0x48,0x8b,0x93,0x50,0x09,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 2384}), 7⟩
  | [0x48,0x89,0x55,0x50] => some ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .rdx), 4⟩
  | [0x48,0x8d,0x7d,0x58] => some ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩
  | [0x48,0x8d,0xb3,0x58,0x09,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rbx, disp := 2392}, 7⟩
  | [0xe8,0xc5,0xd8,0xfe,0xff] => some ⟨.call (.rel (-75579)), 5⟩
  | [0x48,0x83,0xc8,0x01] => some ⟨.bin .or .q (.reg .rax) (.imm 1), 4⟩
  | [0x48,0x83,0xe0,0xfd] => some ⟨.bin .and .q (.reg .rax) (.imm (-3)), 4⟩
  | [0x48,0x89,0x43,0x48] => some ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩
  | [0x48,0xf7,0x43,0x48,0x01,0x00,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 1), 8⟩
  | [0x74,0x6a] => some ⟨.jcc .e 106, 2⟩
  | [0x75,0x63] => some ⟨.jcc .ne 99, 2⟩
  | [0x48,0x8b,0xab,0x88,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rbp) (.mem {base := some .rbx, disp := 2184}), 7⟩
  | [0x48,0x83,0xfd,0xff] => some ⟨.bin .cmp .q (.reg .rbp) (.imm (-1)), 4⟩
  | [0x74,0x56] => some ⟨.jcc .e 86, 2⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x48,0x89,0x7c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩
  | [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
  | [0x48,0x8d,0x74,0x24,0x30] => some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x38] => some ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩
  | [0xe8,0x79,0xdf,0xfe,0xff] => some ⟨.call (.rel (-73863)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x38] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x49,0x8d,0x04,0x07] => some ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩
  | [0x48,0x8b,0x68,0x18] => some ⟨.mov .q (.reg .rbp) (.mem {base := some .rax, disp := 24}), 4⟩
  | [0x48,0x89,0xd9] => some ⟨.mov .q (.reg .rcx) (.reg .rbx), 3⟩
  | [0x4c,0x29,0xf9] => some ⟨.bin .sub .q (.reg .rcx) (.reg .r15), 3⟩
  | [0x48,0x89,0x4c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rcx), 5⟩
  | [0x49,0x8b,0x0c,0x24] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12}), 4⟩
  | [0x48,0x89,0x4c,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩
  | [0x4c,0x89,0xf2] => some ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
  | [0x48,0x8d,0x4c,0x24,0x48] => some ⟨.lea .q .rcx {base := some .rsp, disp := 72}, 5⟩
  | [0xe8,0xe3,0x9f,0xff,0xff] => some ⟨.call (.rel (-24605)), 5⟩
  | [0xeb,0xa4] => some ⟨.jmp (.rel (-92)), 2⟩
  | [0x48,0xa9,0x04,0x00,0x00,0x00] => some ⟨.bin .test .q (.reg .rax) (.imm 4), 6⟩
  | [0x0f,0x84,0xfe,0x00,0x00,0x00] => some ⟨.jcc .e 254, 6⟩
  | [0x48,0x83,0x7b,0x08,0x03] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩
  | [0x0f,0x82,0xf3,0x00,0x00,0x00] => some ⟨.jcc .b 243, 6⟩
  | [0x75,0x6e] => some ⟨.jcc .ne 110, 2⟩
  | [0x48,0x83,0x7b,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | [0x0f,0x85,0xdb,0x00,0x00,0x00] => some ⟨.jcc .ne 219, 6⟩
  | [0xe8,0x73,0xdc,0xfe,0xff] => some ⟨.call (.rel (-74637)), 5⟩
  | [0x48,0x83,0xf8,0x30] => some ⟨.bin .cmp .q (.reg .rax) (.imm 48), 4⟩
  | [0x0f,0x82,0xc1,0x00,0x00,0x00] => some ⟨.jcc .b 193, 6⟩
  | [0xbf,0x04,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdi) (.imm 4), 5⟩
  | [0xbe,0x30,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 48), 5⟩
  | [0xe8,0xde,0xdb,0xfe,0xff] => some ⟨.call (.rel (-74786)), 5⟩
  | [0x0f,0x85,0x92,0x00,0x00,0x00] => some ⟨.jcc .ne 146, 6⟩
  | [0xeb,0x68] => some ⟨.jmp (.rel 104), 2⟩
  | [0xe8,0x10,0xdc,0xfe,0xff] => some ⟨.call (.rel (-74736)), 5⟩
  | [0x72,0x62] => some ⟨.jcc .b 98, 2⟩
  | [0xbf,0x05,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdi) (.imm 5), 5⟩
  | [0xe8,0x7f,0xdb,0xfe,0xff] => some ⟨.call (.rel (-74881)), 5⟩
  | [0x75,0x37] => some ⟨.jcc .ne 55, 2⟩
  | [0xe8,0x50,0xdd,0xfe,0xff] => some ⟨.call (.rel (-74416)), 5⟩
  | [0x48,0x8b,0x43,0x58] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 88}), 4⟩
  | [0x48,0x8b,0x43,0x50] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 80}), 4⟩
  | [0x48,0x83,0x63,0x48,0xfb] => some ⟨.bin .and .q (.mem {base := some .rbx, disp := 72}) (.imm (-5)), 5⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xc4,0x68] => some ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩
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

end Quic.ConnTell.X86_64
