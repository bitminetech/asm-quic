import Expected.QuicStreamDropRxX86
import Expected.QuicStreamAckedLinked
import Expected.QuicHeapFreeX86

namespace Quic.StreamAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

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
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x89 :: 0x7c :: 0x24 :: 0x20 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 0x48 :: 0x8b :: 0x06 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x18 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | 0x48 :: 0x8d :: 0x2c :: 0x07 :: _ =>
    some ⟨.lea .q .rbp {base := some .rdi, index := some .rax}, 4⟩
  | 0x4c :: 0x8b :: 0x66 :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x4c :: 0x8b :: 0x6e :: 0x10 :: _ =>
    some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 16}), 4⟩
  | 0x4d :: 0x01 :: 0xe5 :: _ =>
    some ⟨.bin .add .q (.reg .r13) (.reg .r12), 3⟩
  | 0xf6 :: 0x45 :: 0x31 :: 0x08 :: _ =>
    some ⟨.bin .test .b (.mem {base := some .rbp, disp := 49}) (.imm 8), 4⟩
  | 0x0f :: 0x85 :: 0xa2 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jcc .ne 162, 6⟩
  | 0x48 :: 0x8d :: 0x9d :: 0xc8 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.lea .q .rbx {base := some .rbp, disp := 200}, 7⟩
  | 0x80 :: 0x7e :: 0x18 :: 0x00 :: _ =>
    some ⟨.bin .cmp .b (.mem {base := some .rsi, disp := 24}) (.imm 0), 4⟩
  | 0x74 :: 0x08 :: _ =>
    some ⟨.jcc .e 8, 2⟩
  | 0x80 :: 0x4d :: 0x30 :: 0x20 :: _ =>
    some ⟨.bin .or .b (.mem {base := some .rbp, disp := 48}) (.imm 32), 4⟩
  | 0x80 :: 0x4b :: 0x07 :: 0x80 :: _ =>
    some ⟨.bin .or .b (.mem {base := some .rbx, disp := 7}) (.imm 128), 4⟩
  | 0x48 :: 0x89 :: 0xdf :: _ =>
    some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x4c :: 0x89 :: 0x24 :: 0x24 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp}) (.reg .r12), 4⟩
  | 0x4c :: 0x89 :: 0x6c :: 0x24 :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r13), 5⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x10 :: 0x06 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 6), 9⟩
  | 0x48 :: 0x89 :: 0xe6 :: _ =>
    some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 0xe8 :: 0xde :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 478), 5⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x01 :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩
  | 0x75 :: 0x5b :: _ =>
    some ⟨.jcc .ne 91, 2⟩
  | 0x48 :: 0x8b :: 0x45 :: 0x70 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 112}), 4⟩
  | 0x49 :: 0x39 :: 0xc4 :: _ =>
    some ⟨.bin .cmp .q (.reg .r12) (.reg .rax), 3⟩
  | 0x77 :: 0x0d :: _ =>
    some ⟨.jcc .a 13, 2⟩
  | 0x49 :: 0x39 :: 0xc5 :: _ =>
    some ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩
  | 0x49 :: 0x0f :: 0x47 :: 0xc5 :: _ =>
    some ⟨.cmov .a .q .rax (.reg .r13), 4⟩
  | 0x48 :: 0x89 :: 0x45 :: 0x70 :: _ =>
    some ⟨.mov .q (.mem {base := some .rbp, disp := 112}) (.reg .rax), 4⟩
  | 0xeb :: 0x45 :: _ =>
    some ⟨.jmp (.rel 69), 2⟩
  | 0x48 :: 0x8b :: 0x43 :: 0x58 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 88}), 4⟩
  | 0x73 :: 0x15 :: _ =>
    some ⟨.jcc .ae 21, 2⟩
  | 0x49 :: 0x89 :: 0xc4 :: _ =>
    some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | 0x4c :: 0x8b :: 0x6b :: 0x60 :: _ =>
    some ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 96}), 4⟩
  | 0xc6 :: 0x03 :: 0x05 :: _ =>
    some ⟨.mov .b (.mem {base := some .rbx}) (.imm 5), 3⟩
  | 0xe8 :: 0xa4 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 420), 5⟩
  | 0x48 :: 0x8b :: 0x7c :: 0x24 :: 0x20 :: _ =>
    some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x18 :: _ =>
    some ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩
  | 0xe8 :: 0x35 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 53), 5⟩
  | 0x48 :: 0x89 :: 0xef :: _ =>
    some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | 0x4c :: 0x89 :: 0x26 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi}) (.reg .r12), 3⟩
  | 0x4c :: 0x89 :: 0x6e :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r13), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
  | 0xe8 :: 0xef :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 239), 5⟩
  | 0xeb :: 0x0f :: _ =>
    some ⟨.jmp (.rel 15), 2⟩
  | 0xe8 :: 0x0e :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 14), 5⟩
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
    | 10 => [(.write, s.regs.rsp + 32, 8)]
    | 15 => [(.read, s.regs.rsi, 8)]
    | 18 => [(.write, s.regs.rsp + 24, 8)]
    | 27 => [(.read, s.regs.rsi + 8, 8)]
    | 31 => [(.read, s.regs.rsi + 16, 8)]
    | 38 => [(.read, s.regs.rbp + 49, 1)]
    | 55 => [(.read, s.regs.rsi + 24, 1)]
    | 61 => [(.read, s.regs.rbp + 48, 1), (.write, s.regs.rbp + 48, 1)]
    | 65 => [(.read, s.regs.rbx + 7, 1), (.write, s.regs.rbx + 7, 1)]
    | 72 => [(.write, s.regs.rsp, 8)]
    | 76 => [(.write, s.regs.rsp + 8, 8)]
    | 81 => [(.write, s.regs.rsp + 16, 8)]
    | 93 => [(.write, s.regs.rsp - 8, 8)]
    | 104 => [(.read, s.regs.rbp + 112, 8)]
    | 120 => [(.write, s.regs.rbp + 112, 8)]
    | 126 => [(.read, s.regs.rbx + 88, 8)]
    | 138 => [(.read, s.regs.rbx + 96, 8)]
    | 142 => [(.write, s.regs.rbx, 1)]
    | 151 => [(.write, s.regs.rsp - 8, 8)]
    | 156 => [(.read, s.regs.rsp + 32, 8)]
    | 166 => [(.write, s.regs.rsp - 8, 8)]
    | 177 => [(.write, s.regs.rsi, 8)]
    | 180 => [(.write, s.regs.rsi + 8, 8)]
    | 184 => [(.write, s.regs.rsi + 16, 8)]
    | 188 => [(.write, s.regs.rsp - 8, 8)]
    | 195 => [(.read, s.regs.rsp + 32, 8)]
    | 205 => [(.write, s.regs.rsp - 8, 8)]
    | 216 => [(.read, s.regs.rsp, 8)]
    | 218 => [(.read, s.regs.rsp, 8)]
    | 220 => [(.read, s.regs.rsp, 8)]
    | 221 => [(.read, s.regs.rsp, 8)]
    | 222 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

end Quic.StreamAcked.X86_64
