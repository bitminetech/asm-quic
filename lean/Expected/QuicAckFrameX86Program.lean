import Expected.QuicAckFrameLinked
import Expected.QuicHeapFreeX86

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.AckFrame.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x48,0x83,0xec,0x38] => some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | [0x49,0x89,0xd4] => some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x48,0x89,0xf5] => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | [0x48,0x8d,0x5f,0x50] => some ⟨.lea .q .rbx {base := some .rdi, disp := 80}, 4⟩
  | [0x49,0x89,0xcd] => some ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩
  | [0x48,0x8b,0x0e] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
  | [0xb8,0xa0,0x04,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 1184), 5⟩
  | [0x48,0x29,0xc8] => some ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩
  | [0x48,0x83,0xf8,0x28] => some ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩
  | [0x0f,0x82,0x35,0x02,0x00,0x00] => some ⟨.jcc .b 565, 6⟩
  | [0x4c,0x8b,0x47,0x48] => some ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 72}), 4⟩
  | [0x49,0xff,0xc8] => some ⟨.un .dec .q (.reg .r8), 3⟩
  | [0x48,0x83,0xe8,0x20] => some ⟨.bin .sub .q (.reg .rax) (.imm 32), 4⟩
  | [0x48,0xc1,0xe8,0x04] => some ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩
  | [0x4c,0x39,0xc0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | [0x73,0x03] => some ⟨.jcc .ae 3, 2⟩
  | [0x49,0x89,0xc0] => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | [0x4c,0x89,0x44,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩
  | [0x49,0x8d,0x3c,0x0c] => some ⟨.lea .q .rdi {base := some .r12, index := some .rcx}, 4⟩
  | [0xc6,0x07,0x02] => some ⟨.mov .b (.mem {base := some .rdi}) (.imm 2), 3⟩
  | [0x48,0xff,0xc7] => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | [0x48,0x8b,0x73,0x08] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩
  | [0x48,0x89,0x74,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩
  | [0x48,0xc7,0x44,0x24,0x18,0x08,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩
  | [0x48,0x89,0x7c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x10] => some ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x18] => some ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0x33,0xff,0xfe,0xff] => some ⟨.call (.rel (-65741)), 5⟩
  | [0x85,0xc0] => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | [0x74,0x02] => some ⟨.jcc .e 2, 2⟩
  | [0x0f,0x0b] => some ⟨.ud2, 2⟩
  | [0x48,0x8b,0x7c,0x24,0x30] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0x48,0x8d,0x74,0x24,0x28] => some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | [0x48,0x8b,0x54,0x24,0x20] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x31,0xf6] => some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
  | [0x48,0x83,0x7d,0x10,0x02] => some ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16}) (.imm 2), 5⟩
  | [0x75,0x1e] => some ⟨.jcc .ne 30, 2⟩
  | [0x48,0x8b,0x75,0x08] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8}), 4⟩
  | [0x48,0x2b,0x73,0xd0] => some ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := (-48)}), 4⟩
  | [0x73,0x02] => some ⟨.jcc .ae 2, 2⟩
  | [0x48,0xc1,0xee,0x03] => some ⟨.shift .shr .q (.reg .rsi) (.imm8 3), 4⟩
  | [0x48,0x81,0xfe,0xff,0xff,0xff,0x3f] => some ⟨.bin .cmp .q (.reg .rsi) (.imm 1073741823), 7⟩
  | [0x76,0x05] => some ⟨.jcc .be 5, 2⟩
  | [0xbe,0xff,0xff,0xff,0x3f] => some ⟨.mov .d (.reg .rsi) (.imm 1073741823), 5⟩
  | [0x48,0x89,0xc7] => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | [0xe8,0xc5,0xfe,0xfe,0xff] => some ⟨.call (.rel (-65851)), 5⟩
  | [0x48,0x8b,0x74,0x24,0x08] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0xe8,0x79,0xfe,0xfe,0xff] => some ⟨.call (.rel (-65927)), 5⟩
  | [0x48,0x2b,0x33] => some ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩
  | [0xe8,0x2b,0xfe,0xfe,0xff] => some ⟨.call (.rel (-66005)), 5⟩
  | [0x48,0x83,0x7c,0x24,0x08,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩
  | [0x0f,0x84,0xae,0x00,0x00,0x00] => some ⟨.jcc .e 174, 6⟩
  | [0x48,0x8b,0x33] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩
  | [0x48,0x83,0xc3,0x10] => some ⟨.bin .add .q (.reg .rbx) (.imm 16), 4⟩
  | [0x48,0x2b,0x73,0x08] => some ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩
  | [0x48,0x83,0xee,0x02] => some ⟨.bin .sub .q (.reg .rsi) (.imm 2), 4⟩
  | [0xe8,0xc9,0xfd,0xfe,0xff] => some ⟨.call (.rel (-66103)), 5⟩
  | [0xe8,0x7b,0xfd,0xfe,0xff] => some ⟨.call (.rel (-66181)), 5⟩
  | [0x48,0xff,0x4c,0x24,0x08] => some ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0xe9,0x46,0xff,0xff,0xff] => some ⟨.jmp (.rel (-186)), 5⟩
  | [0x4c,0x29,0xe0] => some ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
  | [0xeb,0x02] => some ⟨.jmp (.rel 2), 2⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x49,0x89,0x45,0x00] => some ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩
  | [0x48,0x83,0xc4,0x38] => some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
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

end Quic.AckFrame.X86_64
