import Expected.QuicSegmentAddLinked
import Expected.QuicHeapFreeX86

namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.SegmentAdd.Registered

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
  | [0x48,0x89,0xcb] => some ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩
  | [0x48,0x8b,0x2e] => some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x8b,0x66,0x08] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩
  | [0x4c,0x8b,0x76,0x10] => some ⟨.mov .q (.reg .r14) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x4c,0x8b,0x6e,0x18] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩
  | [0x49,0x01,0xd5] => some ⟨.bin .add .q (.reg .r13) (.reg .rdx), 3⟩
  | [0x4c,0x01,0xfd] => some ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩
  | [0x48,0x81,0xc5,0x30,0x01,0x00,0x00] => some ⟨.bin .add .q (.reg .rbp) (.imm 304), 7⟩
  | [0x4d,0x39,0xf4] => some ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩
  | [0x0f,0x83,0xc5,0x00,0x00,0x00] => some ⟨.jcc .ae 197, 6⟩
  | [0x48,0x8b,0x4d,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp}), 4⟩
  | [0x48,0x89,0x4c,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩
  | [0x48,0x85,0xc9] => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | [0x74,0x33] => some ⟨.jcc .e 51, 2⟩
  | [0x49,0x8d,0x04,0x0f] => some ⟨.lea .q .rax {base := some .r15, index := some .rcx}, 4⟩
  | [0x48,0x8b,0x50,0x08] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 8}), 4⟩
  | [0x4c,0x8b,0x40,0x10] => some ⟨.mov .q (.reg .r8) (.mem {base := some .rax, disp := 16}), 4⟩
  | [0x49,0x01,0xd0] => some ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩
  | [0x4d,0x39,0xc4] => some ⟨.bin .cmp .q (.reg .r12) (.reg .r8), 3⟩
  | [0x73,0x1a] => some ⟨.jcc .ae 26, 2⟩
  | [0x49,0x39,0xd4] => some ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x72,0x1d] => some ⟨.jcc .b 29, 2⟩
  | [0x4d,0x39,0xf0] => some ⟨.bin .cmp .q (.reg .r8) (.reg .r14), 3⟩
  | [0x0f,0x83,0x95,0x00,0x00,0x00] => some ⟨.jcc .ae 149, 6⟩
  | [0x4c,0x89,0xc1] => some ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩
  | [0x4c,0x29,0xe1] => some ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩
  | [0x49,0x01,0xcd] => some ⟨.bin .add .q (.reg .r13) (.reg .rcx), 3⟩
  | [0x4d,0x89,0xc4] => some ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩
  | [0x48,0x89,0xc5] => some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
  | [0xeb,0xb6] => some ⟨.jmp (.rel (-74)), 2⟩
  | [0x4c,0x89,0xf2] => some ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
  | [0x4c,0x39,0xf2] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .r14), 3⟩
  | [0x49,0x0f,0x47,0xd6] => some ⟨.cmov .a .q .rdx (.reg .r14), 4⟩
  | [0x48,0x89,0x54,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩
  | [0x4c,0x29,0xe2] => some ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩
  | [0x48,0x8d,0x7a,0x18] => some ⟨.lea .q .rdi {base := some .rdx, disp := 24}, 4⟩
  | [0x48,0x89,0x7c,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0x49,0x3b,0xff,0xff] => some ⟨.call (.rel (-50359)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x74,0x46] => some ⟨.jcc .e 70, 2⟩
  | [0x49,0x8d,0x0c,0x07] => some ⟨.lea .q .rcx {base := some .r15, index := some .rax}, 4⟩
  | [0x48,0x8b,0x54,0x24,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x48,0x89,0x11] => some ⟨.mov .q (.mem {base := some .rcx}) (.reg .rdx), 3⟩
  | [0x4c,0x89,0x61,0x08] => some ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .r12), 4⟩
  | [0x48,0x8b,0x54,0x24,0x18] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x89,0x51,0x10] => some ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .rdx), 4⟩
  | [0x48,0x89,0x45,0x00] => some ⟨.mov .q (.mem {base := some .rbp}) (.reg .rax), 4⟩
  | [0x48,0x89,0xcd] => some ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩
  | [0x48,0x83,0xc1,0x18] => some ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩
  | [0x49,0x0f,0xb6,0x45,0x00] => some ⟨.movx .zero .q .b .rax (.mem {base := some .r13}), 5⟩
  | [0x88,0x01] => some ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩
  | [0x49,0x83,0xc5,0x01] => some ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩
  | [0x48,0x83,0xc1,0x01] => some ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
  | [0x48,0x83,0xea,0x01] => some ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩
  | [0x75,0xeb] => some ⟨.jcc .ne (-21), 2⟩
  | [0x4c,0x8b,0x64,0x24,0x18] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0xe9,0x39,0xff,0xff,0xff] => some ⟨.jmp (.rel (-199)), 5⟩
  | [0xb8,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | [0xeb,0x02] => some ⟨.jmp (.rel 2), 2⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x89,0x03] => some ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩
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
    | .movx _ _ size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .add size (.mem ea) _ =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.SegmentAdd.X86_64
