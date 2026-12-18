import Expected.QuicRecordSentLinked
import Expected.QuicHeapFreeX86

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordSent.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x48,0x83,0xec,0x28] => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | [0x48,0x89,0xfb] => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf5] => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | [0x4c,0x8b,0x65,0x00] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rbp}), 4⟩
  | [0x49,0x01,0xdc] => some ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩
  | [0x4c,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x49,0x8d,0xb4,0x24,0xa8,0x08,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r12, disp := 2216}, 8⟩
  | [0x48,0x8d,0x54,0x24,0x08] => some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  | [0xe8,0xa4,0xff,0xff,0xff] => some ⟨.call (.rel (-92)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x01,0xd8] => some ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x49,0x8b,0x8c,0x24,0xa8,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2216}), 8⟩
  | [0x48,0x83,0xc1,0x01] => some ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
  | [0x49,0x89,0x8c,0x24,0xa8,0x08,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r12, disp := 2216}) (.reg .rcx), 8⟩
  | [0x48,0x8b,0x4d,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩
  | [0x48,0x89,0x08] => some ⟨.mov .q (.mem {base := some .rax}) (.reg .rcx), 3⟩
  | [0x48,0x8b,0x8b,0xd0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 208}), 7⟩
  | [0x48,0x89,0x48,0x08] => some ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩
  | [0x4c,0x8b,0x6d,0x18] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩
  | [0x48,0x8b,0x55,0x20] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 32}), 4⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0x48,0xc1,0xe1,0x08] => some ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩
  | [0x4c,0x01,0xe9] => some ⟨.bin .add .q (.reg .rcx) (.reg .r13), 3⟩
  | [0x48,0x03,0x4d,0x10] => some ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩
  | [0x48,0xc1,0xe1,0x10] => some ⟨.shift .shl .q (.reg .rcx) (.imm8 16), 4⟩
  | [0x48,0x03,0x4d,0x28] => some ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 40}), 4⟩
  | [0x48,0x89,0x48,0x10] => some ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩
  | [0x48,0x8d,0x78,0x18] => some ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩
  | [0x48,0x8d,0x75,0x30] => some ⟨.lea .q .rsi {base := some .rbp, disp := 48}, 4⟩
  | [0x48,0xc1,0xe2,0x04] => some ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩
  | [0x48,0x89,0x54,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩
  | [0x48,0x8d,0x54,0x24,0x10] => some ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
  | [0xe8,0xf1,0x5a,0xff,0xff] => some ⟨.call (.rel (-42255)), 5⟩
  | [0x49,0xf7,0xc5,0x04,0x00,0x00,0x00] => some ⟨.bin .test .q (.reg .r13) (.imm 4), 7⟩
  | [0x74,0x14] => some ⟨.jcc .e 20, 2⟩
  | [0x49,0x8b,0x8c,0x24,0xb0,0x08,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2224}), 8⟩
  | [0x49,0x89,0x8c,0x24,0xb0,0x08,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r12, disp := 2224}) (.reg .rcx), 8⟩
  | [0x49,0xf7,0xc5,0x02,0x00,0x00,0x00] => some ⟨.bin .test .q (.reg .r13) (.imm 2), 7⟩
  | [0x74,0x42] => some ⟨.jcc .e 66, 2⟩
  | [0x48,0x8d,0x7d,0x10] => some ⟨.lea .q .rdi {base := some .rbp, disp := 16}, 4⟩
  | [0x48,0x8d,0x74,0x24,0x08] => some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
  | [0xe8,0x7d,0xf7,0xff,0xff] => some ⟨.call (.rel (-2179)), 5⟩
  | [0x4c,0x01,0xe0] => some ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩
  | [0x48,0x8b,0x88,0xe8,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 488}), 7⟩
  | [0x48,0x89,0x88,0xe8,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rax, disp := 488}) (.reg .rcx), 7⟩
  | [0x48,0x89,0x48,0x40] => some ⟨.mov .q (.mem {base := some .rax, disp := 64}) (.reg .rcx), 4⟩
  | [0x48,0x8d,0xb3,0xd0,0x00,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rbx, disp := 208}, 7⟩
  | [0xe8,0x19,0x0d,0x00,0x00] => some ⟨.call (.rel 3353), 5⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xc4,0x28] => some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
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
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.RecordSent.X86_64
