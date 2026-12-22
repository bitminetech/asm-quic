import Expected.QuicDeriveKeysLinked
import Expected.QuicHeapFreeX86

namespace Quic.DeriveKeys.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DeriveKeys.Registered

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
  | [0x48,0x89,0xfb] => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf5] => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x35,0x68,0x10,0x00,0x00] => some ⟨.lea .q .rsi {ripRel := true, disp := 4200}, 7⟩
  | [0xba,0x08,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩
  | [0x31,0xc9] => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | [0x45,0x31,0xc0] => some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  | [0x41,0xb9,0x10,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r9) (.imm 16), 6⟩
  | [0x4c,0x8d,0x55,0x00] => some ⟨.lea .q .r10 {base := some .rbp}, 4⟩
  | [0xe8,0xa9,0xfd,0xff,0xff] => some ⟨.call (.rel (-599)), 5⟩
  | [0x48,0x8d,0x35,0x4d,0x10,0x00,0x00] => some ⟨.lea .q .rsi {ripRel := true, disp := 4173}, 7⟩
  | [0xba,0x07,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩
  | [0x41,0xb9,0x0c,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r9) (.imm 12), 6⟩
  | [0x4c,0x8d,0x55,0x10] => some ⟨.lea .q .r10 {base := some .rbp, disp := 16}, 4⟩
  | [0xe8,0x86,0xfd,0xff,0xff] => some ⟨.call (.rel (-634)), 5⟩
  | [0xc7,0x45,0x1c,0x00,0x00,0x00,0x00] => some ⟨.mov .d (.mem {base := some .rbp, disp := 28}) (.imm 0), 7⟩
  | [0x48,0x8d,0x35,0x2a,0x10,0x00,0x00] => some ⟨.lea .q .rsi {ripRel := true, disp := 4138}, 7⟩
  | [0x4c,0x8d,0x55,0x20] => some ⟨.lea .q .r10 {base := some .rbp, disp := 32}, 4⟩
  | [0xe8,0x5c,0xfd,0xff,0xff] => some ⟨.call (.rel (-676)), 5⟩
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

end Quic.DeriveKeys.X86_64
