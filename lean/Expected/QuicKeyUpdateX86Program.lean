import Expected.QuicKeyUpdateLinked
import Expected.QuicHeapFreeX86

namespace Quic.KeyUpdate.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.KeyUpdate.Registered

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
  | [0x48,0x83,0xec,0x58] => some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | [0x4c,0x8d,0xa3,0x38,0x05,0x00,0x00] => some ⟨.lea .q .r12 {base := some .rbx, disp := 1336}, 7⟩
  | [0x48,0x8d,0xbb,0x98,0x07,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbx, disp := 1944}, 7⟩
  | [0x49,0x8d,0xb4,0x24,0x10,0x01,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r12, disp := 272}, 8⟩
  | [0xba,0x30,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x24] => some ⟨.jcc .ne 36, 2⟩
  | [0x48,0x89,0x54,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x4c,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩
  | [0x48,0x8d,0x54,0x24,0x40] => some ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩
  | [0xe8,0xb4,0xad,0xff,0xff] => some ⟨.call (.rel (-21068)), 5⟩
  | [0x48,0x8b,0x54,0x24,0x40] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x48,0x8b,0x44,0x24,0x48] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x49,0x8d,0xbc,0x24,0x10,0x01,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r12, disp := 272}, 8⟩
  | [0x48,0x8d,0xb3,0x68,0x07,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rbx, disp := 1896}, 7⟩
  | [0xe8,0x69,0xad,0xff,0xff] => some ⟨.call (.rel (-21143)), 5⟩
  | [0x45,0x31,0xed] => some ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
  | [0x4c,0x89,0xe8] => some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | [0x48,0xc1,0xe0,0x05] => some ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩
  | [0x48,0x8d,0x84,0x03,0x28,0x07,0x00,0x00] => some ⟨.lea .q .rax {base := some .rbx, index := some .rax, disp := 1832}, 8⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x48,0x89,0xc7] => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | [0x48,0x8d,0x35,0x74,0x45,0x00,0x00] => some ⟨.lea .q .rsi {ripRel := true, disp := 17780}, 7⟩
  | [0xba,0x07,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩
  | [0x31,0xc9] => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | [0x45,0x31,0xc0] => some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
  | [0x41,0xb9,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩
  | [0x4c,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .r10 {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0xcb,0xb5,0xff,0xff] => some ⟨.call (.rel (-18997)), 5⟩
  | [0x48,0x8b,0x3c,0x24] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0xba,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | [0xe8,0xea,0xac,0xff,0xff] => some ⟨.call (.rel (-21270)), 5⟩
  | [0x49,0xff,0xc5] => some ⟨.un .inc .q (.reg .r13), 3⟩
  | [0x49,0x83,0xfd,0x02] => some ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩
  | [0x0f,0x82,0x77,0xff,0xff,0xff] => some ⟨.jcc .b (-137), 6⟩
  | [0x48,0x8d,0xbb,0x28,0x07,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbx, disp := 1832}, 7⟩
  | [0x48,0x83,0x7b,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | [0x74,0x04] => some ⟨.jcc .e 4, 2⟩
  | [0x48,0x83,0xc7,0x20] => some ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩
  | [0x49,0x8b,0x84,0x24,0x60,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 352}), 8⟩
  | [0x49,0x8b,0x8c,0x24,0x68,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 360}), 8⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x48,0x89,0x4c,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩
  | [0x49,0x8d,0xb4,0x24,0x40,0x01,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r12, disp := 320}, 8⟩
  | [0xe8,0x60,0xb7,0xff,0xff] => some ⟨.call (.rel (-18592)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x20] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x48,0x8b,0x4c,0x24,0x28] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x49,0x89,0x84,0x24,0x60,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r12, disp := 352}) (.reg .rax), 8⟩
  | [0x49,0x89,0x8c,0x24,0x68,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r12, disp := 360}) (.reg .rcx), 8⟩
  | [0xe8,0xf1,0xfd,0xff,0xff] => some ⟨.call (.rel (-527)), 5⟩
  | [0x48,0x83,0xb3,0xc8,0x07,0x00,0x00,0x01] => some ⟨.bin .xor .q (.mem {base := some .rbx, disp := 1992}) (.imm 1), 8⟩
  | [0x48,0xc7,0x83,0xe0,0x07,0x00,0x00,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 2016}) (.imm 0), 11⟩
  | [0x48,0xc7,0x83,0xd0,0x07,0x00,0x00,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.mem {base := some .rbx, disp := 2000}) (.imm (-1)), 11⟩
  | [0x48,0x83,0xc4,0x58] => some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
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

end Quic.KeyUpdate.X86_64
