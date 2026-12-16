import Expected.QuicStreamDropRxX86
import Expected.QuicConfirmImages
import Expected.QuicHeapFreeX86

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | 0x53 :: _ =>
    some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ =>
    some ⟨.push .q (.reg .rbp), 1⟩
  | 0x48 :: 0x83 :: 0xec :: 0x38 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | 0x48 :: 0x89 :: 0xfd :: _ =>
    some ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x1e :: _ =>
    some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xeb :: _ =>
    some ⟨.bin .add .q (.reg .rbx) (.reg .rbp), 3⟩
  | 0x48 :: 0x83 :: 0x4b :: 0x48 :: 0x08 :: _ =>
    some ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 5⟩
  | 0x48 :: 0x8b :: 0x06 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x89 :: 0x04 :: 0x24 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x08 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 1), 9⟩
  | 0x48 :: 0x89 :: 0xe6 :: _ =>
    some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 0xe8 :: 0xc4 :: 0xfe :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-316)), 5⟩
  | 0x48 :: 0x8b :: 0xbb :: 0xf0 :: 0x07 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 2032}), 7⟩
  | 0x48 :: 0x89 :: 0x7c :: 0x24 :: 0x20 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x20 :: _ =>
    some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 0x48 :: 0x89 :: 0xef :: _ =>
    some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | 0xe8 :: 0x4b :: 0x60 :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-40885)), 5⟩
  | 0x48 :: 0xc7 :: 0x83 :: 0xf0 :: 0x07 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rbx, disp := 2032}) (.imm 0), 11⟩
  | 0x31 :: 0xc0 :: _ =>
    some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x38 :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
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
    | 15 => [(.read, s.regs.rbx + 72, 8), (.write, s.regs.rbx + 72, 8)]
    | 20 => [(.read, s.regs.rsi, 8)]
    | 23 => [(.write, s.regs.rsp, 8)]
    | 27 => [(.write, s.regs.rsp + 8, 8)]
    | 39 => [(.write, s.regs.rsp - 8, 8)]
    | 44 => [(.read, s.regs.rbx + 2032, 8)]
    | 51 => [(.write, s.regs.rsp + 32, 8)]
    | 64 => [(.write, s.regs.rsp - 8, 8)]
    | 69 => [(.write, s.regs.rbx + 2032, 8)]
    | 86 => [(.read, s.regs.rsp, 8)]
    | 87 => [(.read, s.regs.rsp, 8)]
    | 88 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

end Quic.Confirm.Machine.X86_64
