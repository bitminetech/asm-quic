import Expected.QuicFinishedMacLinked
import Expected.QuicHeapFreeX86

namespace Quic.FinishedMac.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.FinishedMac.Registered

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
  | [0x48,0x81,0xec,0x48,0x01,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 328), 7⟩
  | [0x49,0x89,0xfc] => some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩
  | [0x49,0x89,0xf5] => some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
  | [0xb8,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 32), 5⟩
  | [0x48,0x89,0x44,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x38,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩
  | [0x48,0x89,0x44,0x24,0x68] => some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩
  | [0x48,0xc7,0x44,0x24,0x58,0x38,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 56), 9⟩
  | [0x48,0xc7,0x44,0x24,0x60,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩
  | [0x4c,0x89,0xe7] => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | [0x48,0x8d,0x35,0x23,0x49,0x00,0x00] => some ⟨.lea .q .rsi {ripRel := true, disp := 18723}, 7⟩
  | [0xba,0x08,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩
  | [0x31,0xc9] => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | [0x45,0x31,0xc0] => some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  | [0x41,0xb9,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩
  | [0x4c,0x8d,0x54,0x24,0x38] => some ⟨.lea .q .r10 {base := some .rsp, disp := 56}, 5⟩
  | [0xe8,0x82,0xb9,0xff,0xff] => some ⟨.call (.rel (-18046)), 5⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0xe8,0x7a,0xfd,0xff,0xff] => some ⟨.call (.rel (-646)), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x70] => some ⟨.lea .q .rdi {base := some .rsp, disp := 112}, 5⟩
  | [0x48,0x8d,0xb5,0x68,0x02,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rbp, disp := 616}, 7⟩
  | [0xba,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x33] => some ⟨.jcc .ne 51, 2⟩
  | [0x48,0x89,0x94,0x24,0x30,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rdx), 8⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x8c,0x24,0x38,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 312}) (.reg .rcx), 8⟩
  | [0x48,0x8d,0x94,0x24,0x30,0x01,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rsp, disp := 304}, 8⟩
  | [0xe8,0x8d,0xb0,0xff,0xff] => some ⟨.call (.rel (-20339)), 5⟩
  | [0x48,0x8b,0x94,0x24,0x30,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 304}), 8⟩
  | [0x48,0x8b,0x84,0x24,0x38,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 312}), 8⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0xc7,0x84,0x24,0x90,0x00,0x00,0x00,0xa0,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.imm 160), 12⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x58] => some ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩
  | [0x48,0x8d,0x94,0x24,0x90,0x00,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rsp, disp := 144}, 8⟩
  | [0x4c,0x89,0xe9] => some ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
  | [0xe8,0xad,0xe0,0x00,0x00] => some ⟨.call (.rel 57517), 5⟩
  | [0x48,0x81,0xc4,0x48,0x01,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 328), 7⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | [0xe8,0x8d,0x14,0xff,0xff] => some ⟨.call (.rel (-60275)), 5⟩
  | _ => none

def width (off : Nat) : Nat :=
  (((x86Sites ++ [(x86Image false).length]).find? (off < ·)).getD off) - off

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

end Quic.FinishedMac.X86_64
