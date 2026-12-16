import Expected.QuicStreamDropRxX86
import Expected.QuicRefLostLinked
import Expected.QuicHeapFreeX86

namespace Quic.RefLost.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | 0x53 :: _ =>
    some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ =>
    some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ =>
    some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ =>
    some ⟨.push .q (.reg .r13), 2⟩
  | 0x74 :: 0x14 :: _ =>
    some ⟨.jcc .e 20, 2⟩
  | 0x74 :: 0x43 :: _ =>
    some ⟨.jcc .e 67, 2⟩
  | 0x75 :: 0x45 :: _ =>
    some ⟨.jcc .ne 69, 2⟩
  | 0x75 :: 0x54 :: _ =>
    some ⟨.jcc .ne 84, 2⟩
  | 0x48 :: 0x89 :: 0x06 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x56 :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rdx), 4⟩
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x89 :: 0xfb :: _ =>
    some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x2e :: _ =>
    some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xdd :: _ =>
    some ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩
  | 0x4c :: 0x8b :: 0x66 :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x49 :: 0x01 :: 0xdc :: _ =>
    some ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩
  | 0x0f :: 0xb6 :: 0x45 :: 0x00 :: _ =>
    some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩
  | 0x45 :: 0x31 :: 0xed :: _ =>
    some ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
  | 0x83 :: 0xf8 :: 0x02 :: _ =>
    some ⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩
  | 0x0f :: 0x84 :: 0x9c :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jcc .e 156, 6⟩
  | 0x83 :: 0xf8 :: 0x01 :: _ =>
    some ⟨.bin .cmp .d (.reg .rax) (.imm 1), 3⟩
  | 0x48 :: 0x8d :: 0x7e :: 0x10 :: _ =>
    some ⟨.lea .q .rdi {base := some .rsi, disp := 16}, 4⟩
  | 0x48 :: 0x89 :: 0xe6 :: _ =>
    some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 0xe8 :: 0xb5 :: 0xf3 :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-3147)), 5⟩
  | 0x48 :: 0x8b :: 0x04 :: 0x24 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | 0x4c :: 0x01 :: 0xe0 :: _ =>
    some ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩
  | 0x48 :: 0xf7 :: 0x00 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .test .q (.mem {base := some .rax}) (.imm 4), 7⟩
  | 0x0f :: 0x85 :: 0xcb :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jcc .ne 203, 6⟩
  | 0x48 :: 0x8b :: 0x4d :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩
  | 0x48 :: 0xc1 :: 0xe1 :: 0x10 :: _ =>
    some ⟨.shift .shl .q (.reg .rcx) (.imm8 16), 4⟩
  | 0x48 :: 0xc1 :: 0xe9 :: 0x10 :: _ =>
    some ⟨.shift .shr .q (.reg .rcx) (.imm8 16), 4⟩
  | 0x48 :: 0x3b :: 0x88 :: 0x80 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rax, disp := 384}), 7⟩
  | 0x0f :: 0x83 :: 0xb2 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jcc .ae 178, 6⟩
  | 0x48 :: 0x89 :: 0x88 :: 0x80 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rax, disp := 384}) (.reg .rcx), 7⟩
  | 0xe9 :: 0xa6 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jmp (.rel 166), 5⟩
  | 0xb9 :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩
  | 0x3c :: 0x03 :: _ =>
    some ⟨.bin .cmp .b (.reg .rax) (.imm 3), 2⟩
  | 0x0f :: 0x84 :: 0x94 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jcc .e 148, 6⟩
  | 0xb9 :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .d (.reg .rcx) (.imm 256), 5⟩
  | 0x3c :: 0x05 :: _ =>
    some ⟨.bin .cmp .b (.reg .rax) (.imm 5), 2⟩
  | 0x0f :: 0x84 :: 0x87 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jcc .e 135, 6⟩
  | 0xb9 :: 0x40 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .d (.reg .rcx) (.imm 64), 5⟩
  | 0x3c :: 0x06 :: _ =>
    some ⟨.bin .cmp .b (.reg .rax) (.imm 6), 2⟩
  | 0x74 :: 0x7e :: _ =>
    some ⟨.jcc .e 126, 2⟩
  | 0x3c :: 0x09 :: _ =>
    some ⟨.bin .cmp .b (.reg .rax) (.imm 9), 2⟩
  | 0x75 :: 0x0d :: _ =>
    some ⟨.jcc .ne 13, 2⟩
  | 0x8b :: 0x4d :: 0x04 :: _ =>
    some ⟨.mov .d (.reg .rcx) (.mem {base := some .rbp, disp := 4}), 3⟩
  | 0x49 :: 0x89 :: 0x8c :: 0x24 :: 0xe0 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 224}) (.reg .rcx), 8⟩
  | 0xeb :: 0x72 :: _ =>
    some ⟨.jmp (.rel 114), 2⟩
  | 0x41 :: 0xbd :: 0x00 :: 0x10 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .d (.reg .r13) (.imm 4096), 6⟩
  | 0x3c :: 0x04 :: _ =>
    some ⟨.bin .cmp .b (.reg .rax) (.imm 4), 2⟩
  | 0x41 :: 0xbd :: 0x00 :: 0x02 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .d (.reg .r13) (.imm 512), 6⟩
  | 0x3c :: 0x07 :: _ =>
    some ⟨.bin .cmp .b (.reg .rax) (.imm 7), 2⟩
  | 0x74 :: 0x0a :: _ =>
    some ⟨.jcc .e 10, 2⟩
  | 0x41 :: 0xbd :: 0x00 :: 0x04 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .d (.reg .r13) (.imm 1024), 6⟩
  | 0x3c :: 0x08 :: _ =>
    some ⟨.bin .cmp .b (.reg .rax) (.imm 8), 2⟩
  | 0x48 :: 0x89 :: 0xe2 :: _ =>
    some ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
  | 0xe8 :: 0x92 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 146), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ =>
    some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x48 :: 0x8d :: 0x3c :: 0x03 :: _ =>
    some ⟨.lea .q .rdi {base := some .rbx, index := some .rax}, 4⟩
  | 0x4d :: 0x85 :: 0xed :: _ =>
    some ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
  | 0x75 :: 0x2f :: _ =>
    some ⟨.jcc .ne 47, 2⟩
  | 0x48 :: 0x8b :: 0x45 :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 8}), 4⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x10 :: _ =>
    some ⟨.shift .shl .q (.reg .rax) (.imm8 16), 4⟩
  | 0x48 :: 0xc1 :: 0xe8 :: 0x10 :: _ =>
    some ⟨.shift .shr .q (.reg .rax) (.imm8 16), 4⟩
  | 0x0f :: 0xb7 :: 0x55 :: 0x0e :: _ =>
    some ⟨.movx .zero .d .w .rdx (.mem {base := some .rbp, disp := 14}), 4⟩
  | 0x48 :: 0x01 :: 0xc2 :: _ =>
    some ⟨.bin .add .q (.reg .rdx) (.reg .rax), 3⟩
  | 0x0f :: 0xb6 :: 0x4d :: 0x01 :: _ =>
    some ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, disp := 1}), 4⟩
  | 0x83 :: 0xe1 :: 0x01 :: _ =>
    some ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩
  | 0x48 :: 0x89 :: 0x4e :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rcx), 4⟩
  | 0xe8 :: 0xd3 :: 0x15 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 5587), 5⟩
  | 0xeb :: 0x0b :: _ =>
    some ⟨.jmp (.rel 11), 2⟩
  | 0x4c :: 0x09 :: 0x6f :: 0x30 :: _ =>
    some ⟨.bin .or .q (.mem {base := some .rdi, disp := 48}) (.reg .r13), 4⟩
  | 0xeb :: 0x05 :: _ =>
    some ⟨.jmp (.rel 5), 2⟩
  | 0x49 :: 0x09 :: 0x4c :: 0x24 :: 0x48 :: _ =>
    some ⟨.bin .or .q (.mem {base := some .r12, disp := 72}) (.reg .rcx), 5⟩
  | 0x31 :: 0xc0 :: _ =>
    some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x28 :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 0x41 :: 0x5d :: _ =>
    some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ =>
    some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ =>
    some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ =>
    some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ =>
    some ⟨.ret, 1⟩
  | _ => none

def width (off : Nat) : Nat :=
  (((x86Sites ++ [x86Image.length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))

def observe (base : Address) (off : Nat) (s : Cpu) : Event :=
  ⟨addr base off, width off, match off with
    | 0 => [(.write, s.regs.rsp - 8, 8)]
    | 1 => [(.write, s.regs.rsp - 8, 8)]
    | 2 => [(.write, s.regs.rsp - 8, 8)]
    | 4 => [(.write, s.regs.rsp - 8, 8)]
    | 13 => [(.read, s.regs.rsi, 8)]
    | 19 => [(.read, s.regs.rsi + 8, 8)]
    | 26 => [(.read, s.regs.rbp, 1)]
    | 54 => [(.write, s.regs.rsp - 8, 8)]
    | 59 => [(.read, s.regs.rsp, 8)]
    | 66 => [(.read, s.regs.rax, 8)]
    | 79 => [(.read, s.regs.rbp + 8, 8)]
    | 91 => [(.read, s.regs.rax + 384, 8)]
    | 104 => [(.write, s.regs.rax + 384, 8)]
    | 155 => [(.read, s.regs.rbp + 4, 4)]
    | 158 => [(.write, s.regs.r12 + 224, 8)]
    | 201 => [(.write, s.regs.rsp - 8, 8)]
    | 206 => [(.read, s.regs.rsp, 8)]
    | 224 => [(.read, s.regs.rbp + 8, 8)]
    | 236 => [(.read, s.regs.rbp + 14, 2)]
    | 243 => [(.read, s.regs.rbp + 1, 1)]
    | 253 => [(.write, s.regs.rsi, 8)]
    | 256 => [(.write, s.regs.rsi + 8, 8)]
    | 260 => [(.write, s.regs.rsi + 16, 8)]
    | 264 => [(.write, s.regs.rsp - 8, 8)]
    | 271 => [(.read, s.regs.rdi + 48, 8), (.write, s.regs.rdi + 48, 8)]
    | 277 => [(.read, s.regs.r12 + 72, 8), (.write, s.regs.r12 + 72, 8)]
    | 288 => [(.read, s.regs.rsp, 8)]
    | 290 => [(.read, s.regs.rsp, 8)]
    | 292 => [(.read, s.regs.rsp, 8)]
    | 293 => [(.read, s.regs.rsp, 8)]
    | 294 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

end Quic.RefLost.X86_64
