import Expected.QuicOnStopSendingLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStopSending.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x48,0x89,0xfb] => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x48,0x89,0xd5] => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | [0x4c,0x8b,0x66,0x10] => some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0xe8,0xdd,0xfa,0xff,0xff] => some ⟨.call (.rel (-1315)), 5⟩
  | [0x48,0x8b,0x4d,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩
  | [0x48,0x85,0xc9] => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | [0x74,0x3a] => some ⟨.jcc .e 58, 2⟩
  | [0x48,0x01,0xd9] => some ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩
  | [0x48,0x8b,0x51,0x30] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 48}), 4⟩
  | [0xf7,0xc2,0x00,0x08,0x00,0x00] => some ⟨.bin .test .d (.reg .rdx) (.imm 2048), 6⟩
  | [0x75,0x2b] => some ⟨.jcc .ne 43, 2⟩
  | [0x4c,0x89,0x61,0x38] => some ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .r12), 4⟩
  | [0x4c,0x89,0x61,0x40] => some ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .r12), 4⟩
  | [0x48,0x81,0xca,0x00,0x0a,0x00,0x00] => some ⟨.bin .or .q (.reg .rdx) (.imm 2560), 7⟩
  | [0xf7,0xc2,0x00,0x40,0x00,0x00] => some ⟨.bin .test .d (.reg .rdx) (.imm 16384), 6⟩
  | [0x75,0x04] => some ⟨.jcc .ne 4, 2⟩
  | [0x48,0x83,0xca,0x08] => some ⟨.bin .or .q (.reg .rdx) (.imm 8), 4⟩
  | [0x48,0x89,0x51,0x30] => some ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rdx), 4⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x75,0x08] => some ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩
  | [0xe8,0x0a,0xf6,0xff,0xff] => some ⟨.call (.rel (-2550)), 5⟩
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

end Quic.OnStopSending.X86_64
