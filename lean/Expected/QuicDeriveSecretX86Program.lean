import Expected.QuicDeriveSecretLinked
import Expected.QuicHeapFreeX86

namespace Quic.DeriveSecret.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DeriveSecret.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x83,0xec,0x28] => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | [0x49,0x89,0xfc] => some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
  | [0x49,0x89,0xf5] => some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
  | [0x48,0x89,0x14,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩
  | [0x48,0x89,0x4c,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rcx), 5⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0xe8,0x2b,0xfe,0xff,0xff] => some ⟨.call (.rel (-469)), 5⟩
  | [0x4c,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x4c,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | [0x48,0x8b,0x14,0x24] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
  | [0x48,0x8d,0x8d,0x68,0x02,0x00,0x00] => some ⟨.lea .q .rcx {base := some .rbp, disp := 616}, 7⟩
  | [0x41,0xb8,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r8) (.imm 32), 6⟩
  | [0x41,0xb9,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩
  | [0x4c,0x8b,0x54,0x24,0x08] => some ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0xe8,0x04,0xba,0xff,0xff] => some ⟨.call (.rel (-17916)), 5⟩
  | [0x48,0x83,0xc4,0x28] => some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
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
    | .movx _ _ size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .and size (.mem ea) _ | .bin .add size (.mem ea) _ | .bin .or size (.mem ea) _
    | .un .inc size (.mem ea) =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.DeriveSecret.X86_64
