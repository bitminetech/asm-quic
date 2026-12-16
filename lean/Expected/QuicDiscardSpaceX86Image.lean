import Expected.QuicStreamDropRxX86
import Expected.QuicDiscardSpaceImages
import Expected.QuicHeapFreeX86

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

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
  | 0x41 :: 0x56 :: _ =>
    some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ =>
    some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x38 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | 0x49 :: 0x89 :: 0xff :: _ =>
    some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x1e :: _ =>
    some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 0x4c :: 0x01 :: 0xfb :: _ =>
    some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | 0x48 :: 0x89 :: 0xf5 :: _ =>
    some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | 0x48 :: 0x8d :: 0x7d :: 0x08 :: _ =>
    some ⟨.lea .q .rdi {base := some .rbp, disp := 8}, 4⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x20 :: _ =>
    some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 0xe8 :: 0xd8 :: 0xfc :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-808)), 5⟩
  | 0x4c :: 0x8b :: 0x64 :: 0x24 :: 0x20 :: _ =>
    some ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 32}), 5⟩
  | 0x49 :: 0x01 :: 0xdc :: _ =>
    some ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩
  | 0x49 :: 0xf7 :: 0x04 :: 0x24 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .test .q (.mem {base := some .r12}) (.imm 4), 8⟩
  | 0x0f :: 0x85 :: 0xb5 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.jcc .ne 181, 6⟩
  | 0x49 :: 0xc7 :: 0x04 :: 0x24 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .r12}) (.imm 4), 8⟩
  | 0x4c :: 0x89 :: 0xff :: _ =>
    some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 0x48 :: 0x89 :: 0xee :: _ =>
    some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0xe8 :: 0x0f :: 0x07 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 1807), 5⟩
  | 0x49 :: 0x8b :: 0xbc :: 0x24 :: 0x70 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rdi) (.mem {base := some .r12, disp := 368}), 8⟩
  | 0x48 :: 0x89 :: 0x7c :: 0x24 :: 0x20 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | 0xe8 :: 0x35 :: 0x61 :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-40651)), 5⟩
  | 0x49 :: 0x8b :: 0xbc :: 0x24 :: 0x88 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rdi) (.mem {base := some .r12, disp := 392}), 8⟩
  | 0xe8 :: 0x1b :: 0x61 :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-40677)), 5⟩
  | 0x49 :: 0xc7 :: 0x84 :: 0x24 :: 0x70 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 368}) (.imm 0), 12⟩
  | 0x49 :: 0xc7 :: 0x84 :: 0x24 :: 0x88 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 392}) (.imm 0), 12⟩
  | 0x49 :: 0xc7 :: 0x84 :: 0x24 :: 0x78 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 376}) (.imm 0), 12⟩
  | 0x49 :: 0xc7 :: 0x84 :: 0x24 :: 0x80 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 384}) (.imm 0), 12⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x28 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 40}) (.imm 0), 9⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x30 :: 0xff :: 0xff :: 0xff :: 0xff :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 48}) (.imm (-1)), 9⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x38 :: 0xff :: 0xff :: 0xff :: 0xff :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 56}) (.imm (-1)), 9⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x40 :: 0xff :: 0xff :: 0xff :: 0xff :: _ =>
    some ⟨.mov .q (.mem {base := some .r12, disp := 64}) (.imm (-1)), 9⟩
  | 0x48 :: 0xc7 :: 0x83 :: 0xf8 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rbx, disp := 2296}) (.imm 0), 11⟩
  | 0x48 :: 0x89 :: 0xdf :: _ =>
    some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x49 :: 0x8d :: 0xb7 :: 0xd0 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
  | 0xe8 :: 0xdd :: 0x11 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 4573), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x38 :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
  | 0x41 :: 0x5f :: _ =>
    some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ =>
    some ⟨.pop .q (.reg .r14), 2⟩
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
    | 6 => [(.write, s.regs.rsp - 8, 8)]
    | 8 => [(.write, s.regs.rsp - 8, 8)]
    | 17 => [(.read, s.regs.rsi, 8)]
    | 35 => [(.write, s.regs.rsp - 8, 8)]
    | 40 => [(.read, s.regs.rsp + 32, 8)]
    | 48 => [(.read, s.regs.r12, 8)]
    | 62 => [(.write, s.regs.r12, 8)]
    | 76 => [(.write, s.regs.rsp - 8, 8)]
    | 81 => [(.read, s.regs.r12 + 368, 8)]
    | 89 => [(.write, s.regs.rsp + 32, 8)]
    | 102 => [(.write, s.regs.rsp - 8, 8)]
    | 107 => [(.read, s.regs.r12 + 392, 8)]
    | 115 => [(.write, s.regs.rsp + 32, 8)]
    | 128 => [(.write, s.regs.rsp - 8, 8)]
    | 133 => [(.write, s.regs.r12 + 368, 8)]
    | 145 => [(.write, s.regs.r12 + 392, 8)]
    | 157 => [(.write, s.regs.r12 + 376, 8)]
    | 169 => [(.write, s.regs.r12 + 384, 8)]
    | 181 => [(.write, s.regs.r12 + 40, 8)]
    | 190 => [(.write, s.regs.r12 + 48, 8)]
    | 199 => [(.write, s.regs.r12 + 56, 8)]
    | 208 => [(.write, s.regs.r12 + 64, 8)]
    | 217 => [(.write, s.regs.rbx + 2296, 8)]
    | 238 => [(.write, s.regs.rsp - 8, 8)]
    | 247 => [(.read, s.regs.rsp, 8)]
    | 249 => [(.read, s.regs.rsp, 8)]
    | 251 => [(.read, s.regs.rsp, 8)]
    | 253 => [(.read, s.regs.rsp, 8)]
    | 255 => [(.read, s.regs.rsp, 8)]
    | 256 => [(.read, s.regs.rsp, 8)]
    | 257 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

end Quic.DiscardSpace.Machine.X86_64
