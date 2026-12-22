import Expected.QuicMaybeKeyUpdateLinked
import Expected.QuicHeapFreeX86

namespace Quic.MaybeKeyUpdate.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.MaybeKeyUpdate.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x48,0x83,0xec,0x08] => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | [0x48,0x83,0x7b,0x08,0x02] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩
  | [0x75,0x58] => some ⟨.jcc .ne 88, 2⟩
  | [0x48,0xf7,0x43,0x48,0x08,0x00,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  | [0x74,0x4e] => some ⟨.jcc .e 78, 2⟩
  | [0x48,0x83,0xbb,0xd8,0x07,0x00,0x00,0xff] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2008}) (.imm (-1)), 8⟩
  | [0x75,0x44] => some ⟨.jcc .ne 68, 2⟩
  | [0x49,0x8b,0x8f,0xc8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 200}), 7⟩
  | [0x48,0x85,0xc9] => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | [0x75,0x05] => some ⟨.jcc .ne 5, 2⟩
  | [0xb9,0x40,0x42,0x0f,0x00] => some ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩
  | [0x48,0x39,0x8b,0xe0,0x07,0x00,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2016}) (.reg .rcx), 7⟩
  | [0x72,0x2a] => some ⟨.jcc .b 42, 2⟩
  | [0x48,0x8b,0x83,0x48,0x05,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1352}), 7⟩
  | [0x48,0x83,0xf8,0xff] => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | [0x74,0x1d] => some ⟨.jcc .e 29, 2⟩
  | [0x48,0x3b,0x83,0xe8,0x07,0x00,0x00] => some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 2024}), 7⟩
  | [0x72,0x14] => some ⟨.jcc .b 20, 2⟩
  | [0xe8,0x6c,0x2c,0xff,0xff] => some ⟨.call (.rel (-54164)), 5⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x49,0x8d,0xb7,0xd0,0x00,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
  | [0xe8,0x0d,0x00,0x00,0x00] => some ⟨.call (.rel 13), 5⟩
  | [0x48,0x83,0xc4,0x08] => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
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
    | .movx _ _ size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .xor size (.mem ea) _ | .bin .and size (.mem ea) _ | .bin .add size (.mem ea) _ | .bin .or size (.mem ea) _
    | .un .inc size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.MaybeKeyUpdate.X86_64
