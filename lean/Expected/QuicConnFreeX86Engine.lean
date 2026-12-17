import Expected.QuicStreamFreeX86Engine
import Expected.QuicConnFreeExecution
import Expected.QuicConnAtX86
import Expected.QuicStreamAtX86
import Expected.QuicStreamIndexX86
import Expected.QuicHeapFreeX86

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnFree.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x83,0xec,0x48] => some ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x48,0x8b,0x1e] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | [0x48,0x8b,0xbb,0xf0,0x07,0x00,0x00] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 2032}), 7⟩
  | [0x48,0x89,0x7c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩
  | [0x48,0x8d,0x74,0x24,0x30] => some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0xe8,0xe0,0x65,0xff,0xff] => some ⟨.call (.rel (-39456)), 5⟩
  | [0x4c,0x8b,0xab,0x90,0x08,0x00,0x00] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 2192}), 7⟩
  | [0x4d,0x85,0xed] => some ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
  | [0x74,0x3e] => some ⟨.jcc .e 62, 2⟩
  | [0x48,0x8b,0x83,0x98,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩
  | [0x48,0xc1,0xe0,0x07] => some ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩
  | [0x4c,0x01,0xe8] => some ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩
  | [0x49,0x8b,0x3c,0x07] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, index := some .rax}), 4⟩
  | [0x48,0x85,0xff] => some ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩
  | [0x74,0x12] => some ⟨.jcc .e 18, 2⟩
  | [0xe8,0xab,0x65,0xff,0xff] => some ⟨.call (.rel (-39509)), 5⟩
  | [0x4c,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | [0xe8,0x96,0x65,0xff,0xff] => some ⟨.call (.rel (-39530)), 5⟩
  | [0x48,0x8b,0xbb,0x48,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 328}), 7⟩
  | [0xe8,0x7d,0x65,0xff,0xff] => some ⟨.call (.rel (-39555)), 5⟩
  | [0x48,0x8d,0xab,0x58,0x01,0x00,0x00] => some ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩
  | [0x41,0xbc,0x03,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r12) (.imm 3), 6⟩
  | [0x48,0x8b,0xbd,0x70,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 368}), 7⟩
  | [0xe8,0x57,0x65,0xff,0xff] => some ⟨.call (.rel (-39593)), 5⟩
  | [0x48,0x8b,0xbd,0x88,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 392}), 7⟩
  | [0xe8,0x3e,0x65,0xff,0xff] => some ⟨.call (.rel (-39618)), 5⟩
  | [0x48,0xc7,0x85,0x70,0x01,0x00,0x00,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbp, disp := 368}) (.imm 0), 11⟩
  | [0x48,0xc7,0x85,0x88,0x01,0x00,0x00,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbp, disp := 392}) (.imm 0), 11⟩
  | [0x48,0x81,0xc5,0xf0,0x01,0x00,0x00] => some ⟨.bin .add .q (.reg .rbp) (.imm 496), 7⟩
  | [0x49,0xff,0xcc] => some ⟨.un .dec .q (.reg .r12), 3⟩
  | [0x75,0xac] => some ⟨.jcc .ne (-84), 2⟩
  | [0x4c,0x8b,0xa3,0x88,0x08,0x00,0x00] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 2184}), 7⟩
  | [0x49,0x83,0xfc,0xff] => some ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  | [0x74,0x37] => some ⟨.jcc .e 55, 2⟩
  | [0x4c,0x89,0x64,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r12), 5⟩
  | [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0x94,0x6a,0xff,0xff] => some ⟨.call (.rel (-38252)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x49,0x8d,0x04,0x07] => some ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩
  | [0x4c,0x8b,0x60,0x18] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rax, disp := 24}), 4⟩
  | [0x48,0x8d,0x74,0x24,0x28] => some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0xfa,0x1b,0x00,0x00] => some ⟨.call (.rel 7162), 5⟩
  | [0xeb,0xc3] => some ⟨.jmp (.rel (-61)), 2⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x89,0x83,0xf0,0x07,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 2032}) (.reg .rax), 7⟩
  | [0x48,0x89,0x83,0x90,0x08,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 2192}) (.reg .rax), 7⟩
  | [0x48,0x89,0x83,0x48,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 328}) (.reg .rax), 7⟩
  | [0x89,0x43,0x04] => some ⟨.mov .d (.mem {base := some .rbx, disp := 4}) (.reg .rax), 3⟩
  | [0x48,0x83,0xc4,0x48] => some ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩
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

def fetchAt (k : Part) (base : Address) (s : Cpu) : Option Instr :=
  match k with
  | .wrapper => fetch base (s.rip - base).toNat s
  | .stream => Quic.StreamFree.X86_64.fetch base (s.rip - base).toNat s
  | .heap => Quic.HeapFree.X86_64.fetch base s
  | .conn => Quic.ConnAt.X86_64.fetch base s
  | .index => Quic.StreamIndex.X86_64.fetch base s
  | .slot => Quic.StreamAt.X86_64.fetch base s

def observation (k : Part) (base : Address) (s : Cpu) (i : Instr) : Event :=
  match k with
  | .heap => Quic.HeapFree.X86_64.observe base (s.rip - base).toNat s
  | _ => observe s i

def engine : Engine Cpu where
  pc s := some s.rip
  instruction k base s e u :=
    s.ms = none ∧ ∃ i, fetchAt k base s = some i ∧
      e = observation k base s i ∧ u = step i s

end Quic.ConnFree.X86_64
