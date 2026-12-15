import Expected.QuicStreamResetLocalLinked
import Expected.QuicStreamDropX86Complete

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x48 :: 0x8b :: 0x0e :: _ =>
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xf9 :: _ =>
    some ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x02 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩
  | 0x48 :: 0x89 :: 0x41 :: 0x40 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x41 :: 0x30 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 48}), 4⟩
  | 0x48 :: 0xa9 :: 0x00 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .test .q (.reg .rax) (.imm 2048), 6⟩
  | 0x75 :: 0x21 :: _ =>
    some ⟨.jcc .ne 33, 2⟩
  | 0x48 :: 0x0d :: 0x00 :: 0x4a :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .or .q (.reg .rax) (.imm 18944), 6⟩
  | 0x48 :: 0xa9 :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .test .q (.reg .rax) (.imm 256), 6⟩
  | 0x75 :: 0x06 :: _ =>
    some ⟨.jcc .ne 6, 2⟩
  | 0x48 :: 0x0d :: 0x00 :: 0x05 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .or .q (.reg .rax) (.imm 1280), 6⟩
  | 0x48 :: 0x83 :: 0xe0 :: 0xf3 :: _ =>
    some ⟨.bin .and .q (.reg .rax) (.imm (-13)), 4⟩
  | 0x48 :: 0x89 :: 0x41 :: 0x30 :: _ =>
    some ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rax), 4⟩
  | 0xe8 :: 0x22 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 34), 5⟩
  | 0x31 :: 0xc0 :: _ =>
    some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0xc3 :: _ =>
    some ⟨.ret, 1⟩
  | _ => none

def width (off : Nat) : Nat :=
  (((x86Sites ++ [x86Image.length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))

def observe (base : Address) (off : Nat) (s : Cpu) : Event :=
  ⟨addr base off, width off, match off with
    | 4 => [(.read, s.regs.rsi, 8)]
    | 10 => [(.read, s.regs.rdx, 8)]
    | 13 => [(.write, s.regs.rcx + 64, 8)]
    | 17 => [(.read, s.regs.rcx + 48, 8)]
    | 53 => [(.write, s.regs.rcx + 48, 8)]
    | 57 => [(.write, s.regs.rsp - 8, 8)]
    | 68 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

inductive Steps (wrapper : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Steps wrapper [] s s
  | wrapper {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = addr wrapper off)
      (live : s.ms = none) (loaded : fetch wrapper off s = some i)
      (tail : Steps wrapper events (step i s) t) :
      Steps wrapper (observe wrapper off s :: events) s t

end Quic.StreamResetLocal.X86_64
