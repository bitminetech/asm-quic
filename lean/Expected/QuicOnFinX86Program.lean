import Expected.QuicOnFinLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnFin.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnFin.Registered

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
  | [0x49,0x89,0xfc] => some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf0] => some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  | [0x48,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x83,0xf8,0x20] => some ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩
  | [0x0f,0x85,0xa4,0x00,0x00,0x00] => some ⟨.jcc .ne 164, 6⟩
  | [0x48,0x8b,0x9d,0x68,0x02,0x00,0x00] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rbp, disp := 616}), 7⟩
  | [0x4c,0x8b,0xad,0x70,0x02,0x00,0x00] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 624}), 7⟩
  | [0x4c,0x8b,0xb5,0x78,0x02,0x00,0x00] => some ⟨.mov .q (.reg .r14) (.mem {base := some .rbp, disp := 632}), 7⟩
  | [0x4c,0x8b,0xbd,0x80,0x02,0x00,0x00] => some ⟨.mov .q (.reg .r15) (.mem {base := some .rbp, disp := 640}), 7⟩
  | [0x48,0x89,0xd7] => some ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0x16,0xd2,0xff,0xff] => some ⟨.call (.rel (-11754)), 5⟩
  | [0x48,0x89,0x9d,0x68,0x02,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbp, disp := 616}) (.reg .rbx), 7⟩
  | [0x4c,0x89,0xad,0x70,0x02,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbp, disp := 624}) (.reg .r13), 7⟩
  | [0x4c,0x89,0xb5,0x78,0x02,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbp, disp := 632}) (.reg .r14), 7⟩
  | [0x4c,0x89,0xbd,0x80,0x02,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbp, disp := 640}) (.reg .r15), 7⟩
  | [0x4c,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x31,0xc9] => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | [0x44,0x0f,0xb6,0x14,0x0f] => some ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .rcx}), 5⟩
  | [0x44,0x88,0x54,0x0c,0x40] => some ⟨.mov .b (.mem {base := some .rsp, index := some .rcx, disp := 64}) (.reg .r10), 5⟩
  | [0x48,0xff,0xc1] => some ⟨.un .inc .q (.reg .rcx), 3⟩
  | [0x48,0x83,0xf9,0x20] => some ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩
  | [0x72,0xed] => some ⟨.jcc .b (-19), 2⟩
  | [0x45,0x31,0xd2] => some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩
  | [0x48,0x8d,0x7c,0x24,0x40] => some ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩
  | [0x48,0xc7,0x44,0x24,0x60,0x20,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 32), 9⟩
  | [0x48,0x8d,0x54,0x24,0x60] => some ⟨.lea .q .rdx {base := some .rsp, disp := 96}, 5⟩
  | [0x48,0x8d,0x4c,0x24,0x68] => some ⟨.lea .q .rcx {base := some .rsp, disp := 104}, 5⟩
  | [0xe8,0x1d,0x83,0xff,0xff] => some ⟨.call (.rel (-31971)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x68] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩
  | [0x83,0xe8,0x01] => some ⟨.bin .sub .d (.reg .rax) (.imm 1), 3⟩
  | [0xb9,0x08,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩
  | [0x48,0xc7,0x44,0xcc,0x18,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, scale := .s8, disp := 24}) (.imm 0), 9⟩
  | [0x48,0xff,0xc9] => some ⟨.un .dec .q (.reg .rcx), 3⟩
  | [0x75,0xf2] => some ⟨.jcc .ne (-14), 2⟩
  | [0x25,0x33,0x01,0x00,0x00] => some ⟨.bin .and .d (.reg .rax) (.imm 307), 5⟩
  | [0xeb,0x05] => some ⟨.jmp (.rel 5), 2⟩
  | [0xb8,0x32,0x01,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 306), 5⟩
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
    | .bin .xor size (.mem ea) _ | .bin .and size (.mem ea) _ | .bin .add size (.mem ea) _ | .bin .or size (.mem ea) _
    | .un .inc size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.OnFin.X86_64
