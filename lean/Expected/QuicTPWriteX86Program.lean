import Expected.QuicTPWriteLinked
import Expected.QuicHeapFreeX86

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.TPWrite.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x48,0x83,0xec,0x68] => some ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩
  | [0x49,0x89,0xfc] => some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf3] => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | [0x49,0x89,0xd5] => some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩
  | [0x48,0x8d,0x7a,0x08] => some ⟨.lea .q .rdi {base := some .rdx, disp := 8}, 4⟩
  | [0x48,0xc7,0x44,0x24,0x30,0x11,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 17), 9⟩
  | [0xbe,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
  | [0x49,0x8b,0x54,0x24,0x50] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 80}), 5⟩
  | [0x48,0x89,0x7c,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩
  | [0x48,0x89,0x74,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
  | [0x48,0x89,0x54,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x28] => some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x30] => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | [0x48,0x8d,0x4c,0x24,0x40] => some ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩
  | [0xe8,0x6e,0xfe,0xff,0xff] => some ⟨.call (.rel (-402)), 5⟩
  | [0x85,0xc0] => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | [0x74,0x02] => some ⟨.jcc .e 2, 2⟩
  | [0x0f,0x0b] => some ⟨.ud2, 2⟩
  | [0x48,0x8b,0x7c,0x24,0x38] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x8d,0x74,0x24,0x48] => some ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩
  | [0x48,0x8b,0x54,0x24,0x40] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x89,0xc7] => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | [0xbe,0x03,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩
  | [0xba,0xac,0x05,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 1452), 5⟩
  | [0xe8,0x1c,0xfe,0xff,0xff] => some ⟨.call (.rel (-484)), 5⟩
  | [0xbe,0x04,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 4), 5⟩
  | [0x49,0x8b,0x54,0x24,0x68] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 104}), 5⟩
  | [0xe8,0xca,0xfd,0xff,0xff] => some ⟨.call (.rel (-566)), 5⟩
  | [0xbe,0x05,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 5), 5⟩
  | [0x49,0x8b,0x54,0x24,0x70] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 112}), 5⟩
  | [0xe8,0x78,0xfd,0xff,0xff] => some ⟨.call (.rel (-648)), 5⟩
  | [0xbe,0x06,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 6), 5⟩
  | [0xe8,0x26,0xfd,0xff,0xff] => some ⟨.call (.rel (-730)), 5⟩
  | [0xbe,0x08,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 8), 5⟩
  | [0x49,0x8b,0x54,0x24,0x78] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 120}), 5⟩
  | [0xe8,0xd4,0xfc,0xff,0xff] => some ⟨.call (.rel (-812)), 5⟩
  | [0xc6,0x00,0x0c] => some ⟨.mov .b (.mem {base := some .rax}) (.imm 12), 3⟩
  | [0xc6,0x40,0x01,0x00] => some ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.imm 0), 4⟩
  | [0xc6,0x40,0x02,0x0f] => some ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.imm 15), 4⟩
  | [0xc6,0x40,0x03,0x08] => some ⟨.mov .b (.mem {base := some .rax, disp := 3}) (.imm 8), 4⟩
  | [0x48,0x8d,0x78,0x04] => some ⟨.lea .q .rdi {base := some .rax, disp := 4}, 4⟩
  | [0x48,0x8d,0x73,0x60] => some ⟨.lea .q .rsi {base := some .rbx, disp := 96}, 4⟩
  | [0xba,0x08,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩
  | [0x48,0x83,0x7b,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | [0x74,0x20] => some ⟨.jcc .e 32, 2⟩
  | [0xc6,0x00,0x00] => some ⟨.mov .b (.mem {base := some .rax}) (.imm 0), 3⟩
  | [0x48,0x8b,0x93,0xe8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 232}), 7⟩
  | [0x88,0x50,0x01] => some ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rdx), 3⟩
  | [0x48,0x8d,0x78,0x02] => some ⟨.lea .q .rdi {base := some .rax, disp := 2}, 4⟩
  | [0x48,0x8d,0xb3,0xf0,0x00,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rbx, disp := 240}, 7⟩
  | [0x4c,0x29,0xe8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩
  | [0x48,0x83,0xe8,0x08] => some ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩
  | [0x49,0x89,0x45,0x00] => some ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xc4,0x68] => some ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩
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

end Quic.TPWrite.X86_64
