import Expected.QuicRandomLinked
import Expected.QuicHeapFreeX86

namespace Quic.Random.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Random.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x81,0xec,0x98,0x00,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩
  | [0x48,0x89,0xfd] => some ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩
  | [0x49,0x89,0xf4] => some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩
  | [0x4d,0x85,0xe4] => some ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
  | [0x0f,0x84,0xd5,0x00,0x00,0x00] => some ⟨.jcc .e 213, 6⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x40,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 64), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩
  | [0x48,0xc7,0x44,0x24,0x30,0x28,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 40), 9⟩
  | [0x49,0x8b,0x87,0xe0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 224}), 7⟩
  | [0x48,0x89,0x44,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x87,0xe8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 232}), 7⟩
  | [0x48,0x89,0x44,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x87,0xf0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 240}), 7⟩
  | [0x48,0x89,0x44,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x87,0xf8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 248}), 7⟩
  | [0x48,0x89,0x44,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x87,0x00,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 256}), 7⟩
  | [0x48,0x89,0x44,0x24,0x58] => some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩
  | [0x48,0xff,0xc0] => some ⟨.un .inc .q (.reg .rax), 3⟩
  | [0x49,0x89,0x87,0x00,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r15, disp := 256}) (.reg .rax), 7⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x60] => some ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩
  | [0xe8,0xd0,0x28,0x01,0x00] => some ⟨.call (.rel 75984), 5⟩
  | [0xba,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | [0x49,0x39,0xd4] => some ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x49,0x0f,0x42,0xd4] => some ⟨.cmov .b .q .rdx (.reg .r12), 4⟩
  | [0x49,0x29,0xd4] => some ⟨.bin .sub .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x33] => some ⟨.jcc .ne 51, 2⟩
  | [0x48,0x89,0x94,0x24,0x80,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x8c,0x24,0x88,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩
  | [0x48,0x8d,0x94,0x24,0x80,0x00,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩
  | [0xe8,0xdd,0xfc,0xff,0xff] => some ⟨.call (.rel (-803)), 5⟩
  | [0x48,0x8b,0x94,0x24,0x80,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩
  | [0x48,0x8b,0x84,0x24,0x88,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x89,0xc5] => some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
  | [0xe9,0x22,0xff,0xff,0xff] => some ⟨.jmp (.rel (-222)), 5⟩
  | [0x48,0x81,0xc4,0x98,0x00,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | [0xe8,0xb0,0x5c,0xff,0xff] => some ⟨.call (.rel (-41808)), 5⟩
  | _ => none

def copyPC (base : Val) := base + 211 + (-803)
def text (win : Bool) := if win then winX86Image else x86Image
def disp (win : Bool) : Val := if win then -41808 else 75984
def shaPC (win : Bool) (base : Val) := base + 144 + disp win

def width (off : Nat) : Nat :=
  (((x86Sites ++ [x86Image.length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))

def observe (s : Cpu) (i : Instr) : Event :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  ⟨s.rip,i.len,match i.op with
    | .call _ | .push .q _ => [(.write,s.regs.rsp-8,8)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.Random.X86_64
