import Expected.QuicInstallKeysLinked
import Expected.QuicHeapFreeX86

namespace Quic.InstallKeys.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.InstallKeys.Registered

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
  | [0x4c,0x69,0xe7,0xf0,0x01,0x00,0x00] => some ⟨.imulr .q .r12 (.reg .rdi) (some 496), 7⟩
  | [0x4e,0x8d,0xa4,0x23,0x58,0x01,0x00,0x00] => some ⟨.lea .q .r12 {base := some .rbx, index := some .r12, disp := 344}, 8⟩
  | [0x49,0x89,0xf5] => some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
  | [0x48,0x89,0x14,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩
  | [0x48,0x83,0x7b,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | [0x75,0x07] => some ⟨.jcc .ne 7, 2⟩
  | [0x49,0x89,0xd5] => some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩
  | [0x48,0x89,0x34,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩
  | [0x4c,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | [0x49,0x8d,0xb4,0x24,0x10,0x01,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r12, disp := 272}, 8⟩
  | [0xe8,0x7e,0xb9,0xff,0xff] => some ⟨.call (.rel (-18050)), 5⟩
  | [0x48,0x8b,0x3c,0x24] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | [0x49,0x8d,0xb4,0x24,0x40,0x01,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r12, disp := 320}, 8⟩
  | [0xe8,0x6d,0xb9,0xff,0xff] => some ⟨.call (.rel (-18067)), 5⟩
  | [0x49,0x83,0x0c,0x24,0x03] => some ⟨.bin .or .q (.mem {base := some .r12}) (.imm 3), 5⟩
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

end Quic.InstallKeys.X86_64
