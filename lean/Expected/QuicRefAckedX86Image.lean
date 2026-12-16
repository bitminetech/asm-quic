import Expected.QuicStreamDropRxX86
import Expected.QuicRefAckedLinked
import Expected.QuicHeapFreeX86

namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | 0x53 :: _ =>
    some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ =>
    some ⟨.push .q (.reg .rbp), 1⟩
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x89 :: 0xfb :: _ =>
    some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x2e :: _ =>
    some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xdd :: _ =>
    some ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩
  | 0x0f :: 0xb6 :: 0x45 :: 0x00 :: _ =>
    some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩
  | 0x83 :: 0xf8 :: 0x02 :: _ =>
    some ⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩
  | 0x74 :: 0x05 :: _ =>
    some ⟨.jcc .e 5, 2⟩
  | 0x83 :: 0xf8 :: 0x07 :: _ =>
    some ⟨.bin .cmp .d (.reg .rax) (.imm 7), 3⟩
  | 0x75 :: 0x56 :: _ =>
    some ⟨.jcc .ne 86, 2⟩
  | 0x48 :: 0x89 :: 0xe2 :: _ =>
    some ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
  | 0xe8 :: 0xeb :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 491), 5⟩
  | 0x48 :: 0x8b :: 0x04 :: 0x24 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ =>
    some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: 0x45 :: _ =>
    some ⟨.jcc .e 69, 2⟩
  | 0x80 :: 0x7d :: 0x00 :: 0x07 :: _ =>
    some ⟨.bin .cmp .b (.mem {base := some .rbp}) (.imm 7), 4⟩
  | 0x74 :: 0x33 :: _ =>
    some ⟨.jcc .e 51, 2⟩
  | 0x48 :: 0x8b :: 0x75 :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8}), 4⟩
  | 0x48 :: 0xc1 :: 0xe6 :: 0x10 :: _ =>
    some ⟨.shift .shl .q (.reg .rsi) (.imm8 16), 4⟩
  | 0x48 :: 0xc1 :: 0xee :: 0x10 :: _ =>
    some ⟨.shift .shr .q (.reg .rsi) (.imm8 16), 4⟩
  | 0x0f :: 0xb7 :: 0x55 :: 0x0e :: _ =>
    some ⟨.movx .zero .d .w .rdx (.mem {base := some .rbp, disp := 14}), 4⟩
  | 0x0f :: 0xb6 :: 0x4d :: 0x01 :: _ =>
    some ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, disp := 1}), 4⟩
  | 0x83 :: 0xe1 :: 0x01 :: _ =>
    some ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩
  | 0x48 :: 0x89 :: 0x54 :: 0x24 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | 0x48 :: 0x89 :: 0x4c :: 0x24 :: 0x18 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩
  | 0x48 :: 0x89 :: 0xdf :: _ =>
    some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x48 :: 0x89 :: 0xe6 :: _ =>
    some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 0xe8 :: 0x7b :: 0x15 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 5499), 5⟩
  | 0xeb :: 0x0c :: _ =>
    some ⟨.jmp (.rel 12), 2⟩
  | 0x48 :: 0x01 :: 0xd8 :: _ =>
    some ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩
  | 0x48 :: 0x8d :: 0x78 :: 0x30 :: _ =>
    some ⟨.lea .q .rdi {base := some .rax, disp := 48}, 4⟩
  | 0xe8 :: 0x9d :: 0x17 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 6045), 5⟩
  | 0x31 :: 0xc0 :: _ =>
    some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x28 :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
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
    | 9 => [(.read, s.regs.rsi, 8)]
    | 15 => [(.read, s.regs.rbp, 1)]
    | 32 => [(.write, s.regs.rsp - 8, 8)]
    | 37 => [(.read, s.regs.rsp, 8)]
    | 46 => [(.read, s.regs.rbp, 1)]
    | 52 => [(.read, s.regs.rbp + 8, 8)]
    | 64 => [(.read, s.regs.rbp + 14, 2)]
    | 68 => [(.read, s.regs.rbp + 1, 1)]
    | 75 => [(.write, s.regs.rsp + 8, 8)]
    | 80 => [(.write, s.regs.rsp + 16, 8)]
    | 85 => [(.write, s.regs.rsp + 24, 8)]
    | 96 => [(.write, s.regs.rsp - 8, 8)]
    | 110 => [(.write, s.regs.rsp - 8, 8)]
    | 121 => [(.read, s.regs.rsp, 8)]
    | 122 => [(.read, s.regs.rsp, 8)]
    | 123 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

end Quic.RefAcked.X86_64
