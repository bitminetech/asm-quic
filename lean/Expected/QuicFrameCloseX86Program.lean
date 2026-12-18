import Expected.QuicFrameCloseLinked
import Expected.QuicHeapFreeX86

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameClose.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x48,0x83,0xec,0x28] => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | [0x48,0x89,0xd3] => some ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩
  | [0x48,0x89,0xcd] => some ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩
  | [0x49,0x89,0xf4] => some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩
  | [0x48,0x89,0xe2] => some ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
  | [0xe8,0xb5,0xf9,0xff,0xff] => some ⟨.call (.rel (-1611)), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x75,0x3b] => some ⟨.jcc .ne 59, 2⟩
  | [0x49,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 8}), 5⟩
  | [0x48,0x2b,0x44,0x24,0x18] => some ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x3b,0x44,0x24,0x10] => some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x72,0x25] => some ⟨.jcc .b 37, 2⟩
  | [0x48,0xc7,0x43,0x58,0x02,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 88}) (.imm 2), 8⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | [0x49,0x83,0x7c,0x24,0x10,0x1c] => some ⟨.bin .cmp .q (.mem {base := some .r12, disp := 16}) (.imm 28), 6⟩
  | [0x74,0x05] => some ⟨.jcc .e 5, 2⟩
  | [0x48,0x8d,0x54,0x24,0x08] => some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  | [0xe8,0xec,0xac,0xff,0xff] => some ⟨.call (.rel (-21268)), 5⟩
  | [0xeb,0x05] => some ⟨.jmp (.rel 5), 2⟩
  | [0xb8,0x02,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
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

end Quic.FrameClose.X86_64
