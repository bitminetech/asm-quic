import Expected.QuicFrameStreamLinked
import Expected.QuicHeapFreeX86

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameStream.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x48,0x83,0xec,0x58] => some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | [0x48,0x89,0xfb] => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x48,0x89,0xd5] => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | [0x49,0x89,0xcc] => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | [0x48,0x8b,0x06] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | [0x4c,0x8b,0x56,0x08] => some ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩
  | [0x4c,0x8b,0x6e,0x18] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩
  | [0x48,0x8b,0x76,0x10] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0x41,0xbb,0x08,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r11) (.imm 8), 6⟩
  | [0x45,0x31,0xc9] => some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
  | [0x4d,0x85,0xdd] => some ⟨.bin .test .q (.reg .r13) (.reg .r11), 3⟩
  | [0x74,0x4c] => some ⟨.jcc .e 76, 2⟩
  | [0x49,0x39,0xf2] => some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩
  | [0x0f,0x83,0xac,0x00,0x00,0x00] => some ⟨.jcc .ae 172, 6⟩
  | [0x42,0x0f,0xb6,0x0c,0x17] => some ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩
  | [0x41,0x89,0xc9] => some ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩
  | [0xc1,0xe9,0x06] => some ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩
  | [0x41,0xb8,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r8) (.imm 1), 6⟩
  | [0x49,0xd3,0xe0] => some ⟨.shift .shl .q (.reg .r8) .cl, 3⟩
  | [0x48,0x89,0xf0] => some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  | [0x4c,0x29,0xd0] => some ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩
  | [0x4c,0x39,0xc0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | [0x0f,0x82,0x89,0x00,0x00,0x00] => some ⟨.jcc .b 137, 6⟩
  | [0x4d,0x01,0xd0] => some ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩
  | [0x41,0x83,0xe1,0x3f] => some ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩
  | [0x49,0xff,0xc2] => some ⟨.un .inc .q (.reg .r10), 3⟩
  | [0x4d,0x39,0xc2] => some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
  | [0x73,0x11] => some ⟨.jcc .ae 17, 2⟩
  | [0x49,0xc1,0xe1,0x08] => some ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩
  | [0x49,0x09,0xc9] => some ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩
  | [0xeb,0xea] => some ⟨.jmp (.rel (-22)), 2⟩
  | [0x4c,0x89,0x0a] => some ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩
  | [0x48,0x83,0xc2,0x08] => some ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩
  | [0x49,0xd1,0xeb] => some ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩
  | [0x49,0x83,0xfb,0x01] => some ⟨.bin .cmp .q (.reg .r11) (.imm 1), 4⟩
  | [0x75,0x9c] => some ⟨.jcc .ne (-100), 2⟩
  | [0x4c,0x29,0xd6] => some ⟨.bin .sub .q (.reg .rsi) (.reg .r10), 3⟩
  | [0x48,0x8b,0x44,0x24,0x38] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
  | [0x48,0x39,0xf0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩
  | [0x77,0x4c] => some ⟨.jcc .a 76, 2⟩
  | [0x41,0xf6,0xc5,0x02] => some ⟨.bin .test .b (.reg .r13) (.imm 2), 4⟩
  | [0x48,0x0f,0x44,0xc6] => some ⟨.cmov .e .q .rax (.reg .rsi), 4⟩
  | [0x48,0x89,0x44,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
  | [0x4c,0x01,0xd0] => some ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x4c,0x89,0xd0] => some ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩
  | [0x83,0xe0,0x07] => some ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩
  | [0x41,0x83,0xe5,0x01] => some ⟨.bin .and .d (.reg .r13) (.imm 1), 4⟩
  | [0x48,0x89,0x44,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
  | [0x4c,0x89,0x6c,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r13), 5⟩
  | [0x49,0x83,0xe2,0xf8] => some ⟨.bin .and .q (.reg .r10) (.imm (-8)), 4⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x4a,0x8d,0x54,0x15,0x00] => some ⟨.lea .q .rdx {base := some .rbp, index := some .r10}, 5⟩
  | [0x4c,0x89,0xe1] => some ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
  | [0xe8,0x39,0xd3,0xff,0xff] => some ⟨.call (.rel (-11463)), 5⟩
  | [0x48,0x8b,0x0c,0x24] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
  | [0x49,0x89,0x4c,0x24,0x08] => some ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩
  | [0xeb,0x05] => some ⟨.jmp (.rel 5), 2⟩
  | [0xb8,0x02,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | [0x48,0x83,0xc4,0x58] => some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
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
    | .movx _ _ size _ (.mem ea) | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.FrameStream.X86_64
