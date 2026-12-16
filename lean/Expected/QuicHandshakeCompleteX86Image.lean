import Expected.QuicStreamDropRxX86
import Expected.QuicHandshakeCompleteImages
import Expected.QuicHeapFreeX86

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | 0x53 :: _ =>
    some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ =>
    some ⟨.push .q (.reg .rbp), 1⟩
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x8b :: 0x1e :: _ =>
    some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xfb :: _ =>
    some ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0xab :: 0xf0 :: 0x07 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rbp) (.mem {base := some .rbx, disp := 2032}), 7⟩
  | 0x48 :: 0x01 :: 0xfd :: _ =>
    some ⟨.bin .add .q (.reg .rbp) (.reg .rdi), 3⟩
  | 0x48 :: 0xc7 :: 0x45 :: 0x00 :: 0x09 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rbp}) (.imm 9), 8⟩
  | 0x48 :: 0x83 :: 0x4b :: 0x48 :: 0x12 :: _ =>
    some ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 18), 5⟩
  | 0x48 :: 0xc7 :: 0x43 :: 0x08 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 8⟩
  | 0x48 :: 0x83 :: 0x7b :: 0x10 :: 0x00 :: _ =>
    some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | 0x74 :: 0x1d :: _ =>
    some ⟨.jcc .e 29, 2⟩
  | 0x48 :: 0x83 :: 0x4b :: 0x48 :: 0x48 :: _ =>
    some ⟨.bin .or .q (.mem {base := some .rbx, disp := 72}) (.imm 72), 5⟩
  | 0x48 :: 0x8b :: 0x06 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x89 :: 0x04 :: 0x24 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x08 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 1), 9⟩
  | 0x48 :: 0x89 :: 0xe6 :: _ =>
    some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 0xe8 :: 0xf1 :: 0x0a :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 2801), 5⟩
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
    | 6 => [(.read, s.regs.rsi, 8)]
    | 12 => [(.read, s.regs.rbx + 2032, 8)]
    | 22 => [(.write, s.regs.rbp, 8)]
    | 30 => [(.read, s.regs.rbx + 72, 8), (.write, s.regs.rbx + 72, 8)]
    | 35 => [(.write, s.regs.rbx + 8, 8)]
    | 43 => [(.read, s.regs.rbx + 16, 8)]
    | 50 => [(.read, s.regs.rbx + 72, 8), (.write, s.regs.rbx + 72, 8)]
    | 55 => [(.read, s.regs.rsi, 8)]
    | 58 => [(.write, s.regs.rsp, 8)]
    | 62 => [(.write, s.regs.rsp + 8, 8)]
    | 74 => [(.write, s.regs.rsp - 8, 8)]
    | 85 => [(.read, s.regs.rsp, 8)]
    | 86 => [(.read, s.regs.rsp, 8)]
    | 87 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

end Quic.HandshakeComplete.Machine.X86_64
