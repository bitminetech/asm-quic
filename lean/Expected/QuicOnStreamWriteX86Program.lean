import Expected.QuicOnStreamWriteLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x48,0x83,0xec,0x28] => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | [0x49,0x89,0xf5] => some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩
  | [0x48,0x89,0x3c,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | [0x48,0x8d,0x77,0x10] => some ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩
  | [0x4c,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | [0x48,0x8d,0x54,0x24,0x08] => some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  | [0xe8,0xde,0x49,0xff,0xff] => some ⟨.call (.rel (-46626)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x0f,0x84,0xe5,0x00,0x00,0x00] => some ⟨.jcc .e 229, 6⟩
  | [0x49,0x8d,0x6c,0x05,0x00] => some ⟨.lea .q .rbp {base := some .r13, index := some .rax}, 5⟩
  | [0x48,0xf7,0x45,0x30,0x10,0x08,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 2064), 8⟩
  | [0x0f,0x85,0xd2,0x00,0x00,0x00] => some ⟨.jcc .ne 210, 6⟩
  | [0x48,0x8b,0x0c,0x24] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
  | [0x48,0x8b,0x41,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}), 4⟩
  | [0x48,0x89,0xc3] => some ⟨.mov .q (.reg .rbx) (.reg .rax), 3⟩
  | [0x0f,0x84,0xbe,0x00,0x00,0x00] => some ⟨.jcc .e 190, 6⟩
  | [0x48,0x8b,0x4d,0x60] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 96}), 4⟩
  | [0x48,0xba,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0x3f] => some ⟨.mov .q (.reg .rdx) (.imm 4611686018427387903), 10⟩
  | [0x48,0x29,0xca] => some ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩
  | [0x48,0x39,0xd0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
  | [0x0f,0x87,0x8c,0x00,0x00,0x00] => some ⟨.jcc .a 140, 6⟩
  | [0x48,0x2b,0x4d,0x58] => some ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rbp, disp := 88}), 4⟩
  | [0x48,0x01,0xc1] => some ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩
  | [0x49,0x8b,0x95,0x90,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 144}), 7⟩
  | [0x48,0x39,0xd1] => some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0x77,0x79] => some ⟨.jcc .a 121, 2⟩
  | [0x48,0x8d,0x78,0x10] => some ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩
  | [0x48,0x89,0x7c,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩
  | [0x48,0x8d,0x74,0x24,0x10] => some ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x18] => some ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩
  | [0xe8,0xb1,0x44,0xff,0xff] => some ⟨.call (.rel (-47951)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x74,0x54] => some ⟨.jcc .e 84, 2⟩
  | [0x49,0x89,0xc4] => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | [0x4b,0x8d,0x44,0x25,0x00] => some ⟨.lea .q .rax {base := some .r13, index := some .r12}, 5⟩
  | [0x48,0xc7,0x00,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩
  | [0x48,0x89,0x58,0x08] => some ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rbx), 4⟩
  | [0x48,0x8b,0x34,0x24] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩
  | [0x48,0x83,0xc6,0x20] => some ⟨.bin .add .q (.reg .rsi) (.imm 32), 4⟩
  | [0x48,0x89,0x5c,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩
  | [0x48,0x8d,0x54,0x24,0x10] => some ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
  | [0xe8,0x09,0x44,0xff,0xff] => some ⟨.call (.rel (-48119)), 5⟩
  | [0x48,0x8b,0x45,0x50] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 80}), 4⟩
  | [0x74,0x07] => some ⟨.jcc .e 7, 2⟩
  | [0x4d,0x89,0x64,0x05,0x00] => some ⟨.mov .q (.mem {base := some .r13, index := some .rax}) (.reg .r12), 5⟩
  | [0xeb,0x0c] => some ⟨.jmp (.rel 12), 2⟩
  | [0x4c,0x89,0x65,0x48] => some ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .r12), 4⟩
  | [0x48,0x8b,0x45,0x60] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 96}), 4⟩
  | [0x48,0x89,0x45,0x58] => some ⟨.mov .q (.mem {base := some .rbp, disp := 88}) (.reg .rax), 4⟩
  | [0x4c,0x89,0x65,0x50] => some ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .r12), 4⟩
  | [0x48,0x01,0x5d,0x60] => some ⟨.bin .add .q (.mem {base := some .rbp, disp := 96}) (.reg .rbx), 4⟩
  | [0xeb,0x18] => some ⟨.jmp (.rel 24), 2⟩
  | [0x48,0xc7,0x04,0x24,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩
  | [0x48,0x8d,0x74,0x24,0x08] => some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
  | [0x48,0x89,0xe2] => some ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩
  | [0xe8,0x9b,0x00,0x00,0x00] => some ⟨.call (.rel 155), 5⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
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

end Quic.OnStreamWrite.X86_64
