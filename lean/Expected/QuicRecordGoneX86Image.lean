import Expected.QuicStreamDropRxX86
import Expected.QuicRecordGoneArtifact
import Expected.QuicHeapFreeX86

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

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
  | 0x48 :: 0x83 :: 0xec :: 0x48 :: _ =>
    some ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩
  | 0x49 :: 0x89 :: 0xff :: _ =>
    some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x1e :: _ =>
    some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x8b :: 0x6e :: 0x08 :: _ =>
    some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x4c :: 0x8b :: 0x66 :: 0x10 :: _ =>
    some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩
  | 0x4c :: 0x01 :: 0xfb :: _ =>
    some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | 0x4c :: 0x01 :: 0xfd :: _ =>
    some ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩
  | 0x4c :: 0x8b :: 0x6d :: 0x10 :: _ =>
    some ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 16}), 4⟩
  | 0x4c :: 0x89 :: 0xe8 :: _ =>
    some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | 0x48 :: 0x25 :: 0xff :: 0xff :: 0xff :: 0xfe :: _ =>
    some ⟨.bin .and .q (.reg .rax) (.imm (-16777217)), 6⟩
  | 0x48 :: 0x89 :: 0x45 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩
  | 0x41 :: 0xf7 :: 0xc5 :: 0x00 :: 0x00 :: 0x00 :: 0x04 :: _ =>
    some ⟨.bin .test .d (.reg .r13) (.imm 67108864), 7⟩
  | 0x74 :: 0x19 :: _ =>
    some ⟨.jcc .e 25, 2⟩
  | 0x41 :: 0x0f :: 0xb7 :: 0xc5 :: _ =>
    some ⟨.movx .zero .d .w .rax (.reg .r13), 4⟩
  | 0x48 :: 0x8b :: 0x8b :: 0xb0 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 2224}), 7⟩
  | 0x48 :: 0x29 :: 0xc1 :: _ =>
    some ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩
  | 0x73 :: 0x02 :: _ =>
    some ⟨.jcc .ae 2, 2⟩
  | 0x31 :: 0xc9 :: _ =>
    some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x48 :: 0x89 :: 0x8b :: 0xb0 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rbx, disp := 2224}) (.reg .rcx), 7⟩
  | 0x41 :: 0xf7 :: 0xc5 :: 0x00 :: 0x00 :: 0x00 :: 0x02 :: _ =>
    some ⟨.bin .test .d (.reg .r13) (.imm 33554432), 7⟩
  | 0x74 :: 0x3e :: _ =>
    some ⟨.jcc .e 62, 2⟩
  | 0x4c :: 0x89 :: 0xee :: _ =>
    some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | 0x48 :: 0xc1 :: 0xee :: 0x10 :: _ =>
    some ⟨.shift .shr .q (.reg .rsi) (.imm8 16), 4⟩
  | 0x40 :: 0x0f :: 0xb6 :: 0xf6 :: _ =>
    some ⟨.movx .zero .d .b .rsi (.reg .rsi), 4⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x20 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
  | 0x48 :: 0x8d :: 0x7c :: 0x24 :: 0x20 :: _ =>
    some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x28 :: _ =>
    some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | 0xe8 :: 0x83 :: 0xf6 :: 0xff :: 0xff :: _ =>
    some ⟨.call (.rel (-2429)), 5⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x28 :: _ =>
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | 0x48 :: 0x8d :: 0x04 :: 0x03 :: _ =>
    some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | 0x48 :: 0x8b :: 0x88 :: 0xe8 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 488}), 7⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ =>
    some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x74 :: 0x03 :: _ =>
    some ⟨.jcc .e 3, 2⟩
  | 0x48 :: 0xff :: 0xc9 :: _ =>
    some ⟨.un .dec .q (.reg .rcx), 3⟩
  | 0x48 :: 0x89 :: 0x88 :: 0xe8 :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.mem {base := some .rax, disp := 488}) (.reg .rcx), 7⟩
  | 0x48 :: 0xc1 :: 0xe8 :: 0x20 :: _ =>
    some ⟨.shift .shr .q (.reg .rax) (.imm8 32), 4⟩
  | 0x25 :: 0xff :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .and .d (.reg .rax) (.imm 255), 5⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | 0x48 :: 0x8d :: 0x45 :: 0x18 :: _ =>
    some ⟨.lea .q .rax {base := some .rbp, disp := 24}, 4⟩
  | 0x4c :: 0x29 :: 0xf8 :: _ =>
    some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x20 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | 0x4c :: 0x29 :: 0xfb :: _ =>
    some ⟨.bin .sub .q (.reg .rbx) (.reg .r15), 3⟩
  | 0x48 :: 0x83 :: 0x7c :: 0x24 :: 0x08 :: 0x00 :: _ =>
    some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩
  | 0x74 :: 0x32 :: _ =>
    some ⟨.jcc .e 50, 2⟩
  | 0x4c :: 0x89 :: 0xff :: _ =>
    some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x20 :: _ =>
    some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 0x4d :: 0x85 :: 0xe4 :: _ =>
    some ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
  | 0x74 :: 0x07 :: _ =>
    some ⟨.jcc .e 7, 2⟩
  | 0xe8 :: 0x8a :: 0x01 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 394), 5⟩
  | 0xeb :: 0x11 :: _ =>
    some ⟨.jmp (.rel 17), 2⟩
  | 0x48 :: 0x89 :: 0x5e :: 0x08 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rbx), 4⟩
  | 0x0f :: 0xb6 :: 0x45 :: 0x12 :: _ =>
    some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, disp := 18}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
  | 0xe8 :: 0x27 :: 0x02 :: 0x00 :: 0x00 :: _ =>
    some ⟨.call (.rel 551), 5⟩
  | 0x48 :: 0x83 :: 0x44 :: 0x24 :: 0x20 :: 0x10 :: _ =>
    some ⟨.bin .add .q (.mem {base := some .rsp, disp := 32}) (.imm 16), 6⟩
  | 0x48 :: 0xff :: 0x4c :: 0x24 :: 0x08 :: _ =>
    some ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩
  | 0xeb :: 0xc6 :: _ =>
    some ⟨.jmp (.rel (-58)), 2⟩
  | 0x31 :: 0xc0 :: _ =>
    some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x48 :: _ =>
    some ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩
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
    | 20 => [(.read, s.regs.rsi + 8, 8)]
    | 24 => [(.read, s.regs.rsi + 16, 8)]
    | 34 => [(.read, s.regs.rbp + 16, 8)]
    | 47 => [(.write, s.regs.rbp + 16, 8)]
    | 64 => [(.read, s.regs.rbx + 2224, 8)]
    | 78 => [(.write, s.regs.rbx + 2224, 8)]
    | 105 => [(.write, s.regs.rsp + 32, 8)]
    | 120 => [(.write, s.regs.rsp - 8, 8)]
    | 125 => [(.read, s.regs.rsp + 40, 8)]
    | 134 => [(.read, s.regs.rax + 488, 8)]
    | 149 => [(.write, s.regs.rax + 488, 8)]
    | 168 => [(.write, s.regs.rsp + 8, 8)]
    | 180 => [(.write, s.regs.rsp + 32, 8)]
    | 188 => [(.read, s.regs.rsp + 8, 8)]
    | 209 => [(.write, s.regs.rsp - 8, 8)]
    | 216 => [(.write, s.regs.rsi + 8, 8)]
    | 220 => [(.read, s.regs.rbp + 18, 1)]
    | 224 => [(.write, s.regs.rsi + 16, 8)]
    | 228 => [(.write, s.regs.rsp - 8, 8)]
    | 233 => [(.read, s.regs.rsp + 32, 8), (.write, s.regs.rsp + 32, 8)]
    | 239 => [(.read, s.regs.rsp + 8, 8), (.write, s.regs.rsp + 8, 8)]
    | 252 => [(.read, s.regs.rsp, 8)]
    | 254 => [(.read, s.regs.rsp, 8)]
    | 256 => [(.read, s.regs.rsp, 8)]
    | 258 => [(.read, s.regs.rsp, 8)]
    | 260 => [(.read, s.regs.rsp, 8)]
    | 261 => [(.read, s.regs.rsp, 8)]
    | 262 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

end Quic.RecordGone.X86_64
