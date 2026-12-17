import Expected.QuicStreamFreeExecution
import Expected.QuicConnAtX86
import Expected.QuicStreamAtX86
import Expected.QuicStreamIndexX86
import Expected.QuicHeapFreeX86

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered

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
  | [0x48,0x8b,0x06] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | [0x49,0x8d,0x2c,0x07] => some ⟨.lea .q .rbp {base := some .r15, index := some .rax}, 4⟩
  | [0x48,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | [0x48,0x83,0xc6,0x08] => some ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩
  | [0x49,0x8d,0xbf,0x90,0x03,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0xe8,0x30,0x4e,0xff,0xff] => some ⟨.call (.rel (-45520)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x49,0x8d,0x04,0x07] => some ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩
  | [0x49,0x89,0xc4] => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | [0x48,0x8b,0x7d,0x48] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 72}), 4⟩
  | [0x48,0x85,0xff] => some ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩
  | [0x74,0x1c] => some ⟨.jcc .e 28, 2⟩
  | [0x49,0x8b,0x04,0x3f] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, index := some .rdi}), 4⟩
  | [0x48,0x89,0x45,0x48] => some ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .rax), 4⟩
  | [0x48,0x89,0x7c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩
  | [0x48,0x8d,0x74,0x24,0x30] => some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0xe8,0x81,0x48,0xff,0xff] => some ⟨.call (.rel (-46975)), 5⟩
  | [0xeb,0xdb] => some ⟨.jmp (.rel (-37)), 2⟩
  | [0x48,0x8b,0xbd,0x30,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 304}), 7⟩
  | [0x74,0x1f] => some ⟨.jcc .e 31, 2⟩
  | [0x48,0x89,0x85,0x30,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbp, disp := 304}) (.reg .rax), 7⟩
  | [0xe8,0x56,0x48,0xff,0xff] => some ⟨.call (.rel (-47018)), 5⟩
  | [0xeb,0xd5] => some ⟨.jmp (.rel (-43)), 2⟩
  | [0x48,0x89,0xe8] => some ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
  | [0x4c,0x29,0xf8] => some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0xf3,0x4d,0xff,0xff] => some ⟨.call (.rel (-45581)), 5⟩
  | [0x4c,0x8b,0x6c,0x24,0x28] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x49,0x8b,0x84,0x24,0x88,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 2184}), 8⟩
  | [0x4c,0x39,0xe8] => some ⟨.bin .cmp .q (.reg .rax) (.reg .r13), 3⟩
  | [0x75,0x0e] => some ⟨.jcc .ne 14, 2⟩
  | [0x48,0x8b,0x4d,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 24}), 4⟩
  | [0x49,0x89,0x8c,0x24,0x88,0x08,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r12, disp := 2184}) (.reg .rcx), 8⟩
  | [0xeb,0x43] => some ⟨.jmp (.rel 67), 2⟩
  | [0x48,0x83,0xf8,0xff] => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | [0x74,0x3d] => some ⟨.jcc .e 61, 2⟩
  | [0x48,0x89,0xc7] => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | [0x48,0x89,0x7c,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | [0xe8,0x8f,0x4d,0xff,0xff] => some ⟨.call (.rel (-45681)), 5⟩
  | [0x48,0x8b,0x48,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩
  | [0x4c,0x39,0xe9] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r13), 3⟩
  | [0x74,0x05] => some ⟨.jcc .e 5, 2⟩
  | [0x48,0x89,0xc8] => some ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩
  | [0xeb,0xc5] => some ⟨.jmp (.rel (-59)), 2⟩
  | [0x48,0x89,0x48,0x18] => some ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rcx), 4⟩
  | [0xc7,0x45,0x04,0x00,0x00,0x00,0x00] => some ⟨.mov .d (.mem {base := some .rbp, disp := 4}) (.imm 0), 7⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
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

end Quic.StreamFree.X86_64
