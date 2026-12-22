import Expected.QuicReseedLinked
import Expected.QuicHeapFreeX86

namespace Quic.Reseed.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Reseed.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x81,0xec,0x88,0x00,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x58,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 88), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩
  | [0x48,0xc7,0x44,0x24,0x30,0x40,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 64), 9⟩
  | [0x49,0x8b,0x87,0xe0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 224}), 7⟩
  | [0x48,0x89,0x44,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x87,0xe8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 232}), 7⟩
  | [0x48,0x89,0x44,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x87,0xf0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 240}), 7⟩
  | [0x48,0x89,0x44,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩
  | [0x49,0x8b,0x87,0xf8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 248}), 7⟩
  | [0x48,0x89,0x44,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x07] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩
  | [0x48,0x89,0x44,0x24,0x58] => some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x47,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩
  | [0x48,0x89,0x44,0x24,0x60] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x47,0x10] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩
  | [0x48,0x89,0x44,0x24,0x68] => some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x47,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩
  | [0x48,0x89,0x44,0x24,0x70] => some ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x49,0x8d,0xb7,0xe0,0x00,0x00,0x00] => some ⟨.lea .q .rsi {base := some .r15, disp := 224}, 7⟩
  | [0xe8,0xc0,0x27,0x01,0x00] => some ⟨.call (.rel 75712), 5⟩
  | [0x48,0x81,0xc4,0x88,0x00,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | [0xe8,0xa0,0x5b,0xff,0xff] => some ⟨.call (.rel (-42080)), 5⟩
  | _ => none

def text (win : Bool) := if win then winX86Image else x86Image
def disp (win : Bool) : Val := if win then -42080 else 75712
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
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.Reseed.X86_64
