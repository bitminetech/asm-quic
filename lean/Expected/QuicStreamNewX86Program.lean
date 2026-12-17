import Expected.QuicStreamNewLinked
import Expected.QuicHeapFreeX86

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamNew.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x83,0xec,0x38] => some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf5] => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | [0x48,0x8b,0x1e] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | [0x49,0x03,0xbf,0xa0,0x03,0x00,0x00] => some ⟨.bin .add .q (.reg .rdi) (.mem {base := some .r15, disp := 928}), 7⟩
  | [0x49,0x89,0xfd] => some ⟨.mov .q (.reg .r13) (.reg .rdi), 3⟩
  | [0x49,0x8d,0xb7,0xa8,0x03,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r15, disp := 936}, 7⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x60,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 352), 9⟩
  | [0x48,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x4c,0x24,0x28] => some ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0x00,0x4e,0xff,0xff] => some ⟨.call (.rel (-45568)), 5⟩
  | [0x85,0xc0] => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | [0x0f,0x85,0xb7,0x00,0x00,0x00] => some ⟨.jcc .ne 183, 6⟩
  | [0x4c,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | [0x4c,0x03,0x6c,0x24,0x28] => some ⟨.bin .add .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x48,0x89,0xd8] => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x4c,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x49,0x8d,0xbf,0x90,0x03,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0xdf,0x4e,0xff,0xff] => some ⟨.call (.rel (-45345)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x49,0x89,0x45,0x08] => some ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rax), 4⟩
  | [0x8b,0x03] => some ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}), 2⟩
  | [0x49,0x89,0x45,0x10] => some ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x55,0x08] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩
  | [0x49,0x89,0x55,0x20] => some ⟨.mov .q (.mem {base := some .r13, disp := 32}) (.reg .rdx), 4⟩
  | [0x48,0x8b,0x45,0x10] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16}), 4⟩
  | [0x49,0x89,0x45,0x28] => some ⟨.mov .q (.mem {base := some .r13, disp := 40}) (.reg .rax), 4⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xfa,0xff] => some ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩
  | [0x0f,0x94,0xc0] => some ⟨.setcc .e (.reg .rax), 3⟩
  | [0x48,0x8b,0x8c,0xc3,0x10,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, index := some .rax, scale := .s8, disp := 2064}), 8⟩
  | [0x49,0x89,0x4d,0x78] => some ⟨.mov .q (.mem {base := some .r13, disp := 120}) (.reg .rcx), 4⟩
  | [0x83,0xc8,0x02] => some ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩
  | [0x49,0x89,0x45,0x30] => some ⟨.mov .q (.mem {base := some .r13, disp := 48}) (.reg .rax), 4⟩
  | [0x49,0xc7,0x85,0x48,0x01,0x00,0x00,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.mem {base := some .r13, disp := 328}) (.imm (-1)), 11⟩
  | [0x49,0x8b,0x87,0x80,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 128}), 7⟩
  | [0x49,0x89,0x85,0x50,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r13, disp := 336}) (.reg .rax), 7⟩
  | [0x48,0x8b,0x83,0x88,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩
  | [0x49,0x89,0x45,0x18] => some ⟨.mov .q (.mem {base := some .r13, disp := 24}) (.reg .rax), 4⟩
  | [0x4c,0x89,0xe8] => some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
  | [0xe8,0xbf,0x4e,0xff,0xff] => some ⟨.call (.rel (-45377)), 5⟩
  | [0x48,0x89,0x83,0x88,0x08,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 2184}) (.reg .rax), 7⟩
  | [0x48,0x83,0xc4,0x38] => some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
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
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .add size (.mem ea) _ =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.StreamNew.X86_64
