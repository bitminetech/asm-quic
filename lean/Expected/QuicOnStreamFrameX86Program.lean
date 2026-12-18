import Expected.QuicOnStreamFrameLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamFrame.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x83,0xec,0x28] => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | [0x49,0x89,0xff] => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | [0x49,0x89,0xf4] => some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩
  | [0x49,0x89,0xd5] => some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩
  | [0x49,0x89,0xce] => some ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
  | [0x49,0x8b,0x5c,0x24,0x10] => some ⟨.mov .q (.reg .rbx) (.mem {base := some .r12, disp := 16}), 5⟩
  | [0x49,0x03,0x5c,0x24,0x18] => some ⟨.bin .add .q (.reg .rbx) (.mem {base := some .r12, disp := 24}), 5⟩
  | [0x0f,0x82,0xa4,0x00,0x00,0x00] => some ⟨.jcc .b 164, 6⟩
  | [0x48,0x89,0xd8] => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x48,0xc1,0xe8,0x3e] => some ⟨.shift .shr .q (.reg .rax) (.imm8 62), 4⟩
  | [0x0f,0x85,0x97,0x00,0x00,0x00] => some ⟨.jcc .ne 151, 6⟩
  | [0x4c,0x89,0xf2] => some ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩
  | [0xe8,0xf1,0xfd,0xff,0xff] => some ⟨.call (.rel (-527)), 5⟩
  | [0x49,0x8b,0x6e,0x08] => some ⟨.mov .q (.reg .rbp) (.mem {base := some .r14, disp := 8}), 4⟩
  | [0x48,0x85,0xed] => some ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩
  | [0x0f,0x84,0x91,0x00,0x00,0x00] => some ⟨.jcc .e 145, 6⟩
  | [0x4c,0x01,0xfd] => some ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩
  | [0x48,0xf7,0x45,0x30,0x00,0x01,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 256), 8⟩
  | [0x0f,0x85,0x80,0x00,0x00,0x00] => some ⟨.jcc .ne 128, 6⟩
  | [0x49,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 40}), 5⟩
  | [0x48,0x89,0x5c,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩
  | [0x48,0x89,0x44,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x49,0x8b,0x34,0x24] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩
  | [0x4c,0x01,0xfe] => some ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩
  | [0x48,0x8d,0x54,0x24,0x10] => some ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩
  | [0x4c,0x89,0xf1] => some ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩
  | [0xe8,0xdd,0xfe,0xff,0xff] => some ⟨.call (.rel (-291)), 5⟩
  | [0x49,0x83,0x3e,0x00] => some ⟨.bin .cmp .q (.mem {base := some .r14}) (.imm 0), 4⟩
  | [0x75,0x54] => some ⟨.jcc .ne 84, 2⟩
  | [0x48,0x8b,0x85,0x38,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 312}), 7⟩
  | [0x49,0x8b,0x54,0x24,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 16}), 5⟩
  | [0x48,0x39,0xd0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
  | [0x48,0x0f,0x42,0xc2] => some ⟨.cmov .b .q .rax (.reg .rdx), 4⟩
  | [0x48,0x39,0xd8] => some ⟨.bin .cmp .q (.reg .rax) (.reg .rbx), 3⟩
  | [0x73,0x3c] => some ⟨.jcc .ae 60, 2⟩
  | [0x48,0x89,0x44,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩
  | [0x48,0x29,0xd0] => some ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩
  | [0x49,0x03,0x44,0x24,0x20] => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .r12, disp := 32}), 5⟩
  | [0x49,0x8b,0x46,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x4c,0x89,0xff] => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | [0x48,0x89,0xe6] => some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | [0x4c,0x89,0xea] => some ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩
  | [0xe8,0x24,0x00,0x00,0x00] => some ⟨.call (.rel 36), 5⟩
  | [0xeb,0x0f] => some ⟨.jmp (.rel 15), 2⟩
  | [0x49,0xc7,0x06,0x03,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r14}) (.imm 3), 7⟩
  | [0x49,0xc7,0x46,0x08,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 0), 8⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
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
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .bin .add size (.mem ea) _ =>
      [(.read,ea.addr s nr,size.bytes),(.write,ea.addr s nr,size.bytes)]
    | .bin .test size (.mem ea) _ | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.OnStreamFrame.X86_64
