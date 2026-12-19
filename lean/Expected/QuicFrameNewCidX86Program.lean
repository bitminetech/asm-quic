import Expected.QuicFrameNewCidLinked
import Expected.QuicHeapFreeX86

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameNewCid.Registered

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
  | [0x48,0x8b,0x76,0x10] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩
  | [0x48,0x89,0x44,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x48,0x8d,0x54,0x24,0x28] => some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩
  | [0x41,0xbb,0x10,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r11) (.imm 16), 6⟩
  | [0x49,0x39,0xf2] => some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩
  | [0x0f,0x83,0x71,0x02,0x00,0x00] => some ⟨.jcc .ae 625, 6⟩
  | [0x42,0x0f,0xb6,0x0c,0x17] => some ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩
  | [0x41,0x89,0xc9] => some ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩
  | [0xc1,0xe9,0x06] => some ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩
  | [0x41,0xb8,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .r8) (.imm 1), 6⟩
  | [0x49,0xd3,0xe0] => some ⟨.shift .shl .q (.reg .r8) .cl, 3⟩
  | [0x48,0x89,0xf0] => some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  | [0x4c,0x29,0xd0] => some ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩
  | [0x4c,0x39,0xc0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | [0x0f,0x82,0x4e,0x02,0x00,0x00] => some ⟨.jcc .b 590, 6⟩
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
  | [0x49,0x83,0xfb,0x04] => some ⟨.bin .cmp .q (.reg .r11) (.imm 4), 4⟩
  | [0x75,0xa4] => some ⟨.jcc .ne (-92), 2⟩
  | [0x4c,0x8b,0x6c,0x24,0x28] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0x48,0x8b,0x7c,0x24,0x20] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x48,0x01,0xfb] => some ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x4d,0x39,0xcd] => some ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩
  | [0x0f,0x82,0x08,0x02,0x00,0x00] => some ⟨.jcc .b 520, 6⟩
  | [0x0f,0x83,0xff,0x01,0x00,0x00] => some ⟨.jcc .ae 511, 6⟩
  | [0x42,0x0f,0xb6,0x4c,0x15,0x00] => some ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, index := some .r10}), 6⟩
  | [0x48,0x85,0xc9] => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | [0x0f,0x84,0xed,0x01,0x00,0x00] => some ⟨.jcc .e 493, 6⟩
  | [0x48,0xc7,0xc0,0x14,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.imm 20), 7⟩
  | [0x48,0x39,0xc8] => some ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  | [0x0f,0x82,0xdd,0x01,0x00,0x00] => some ⟨.jcc .b 477, 6⟩
  | [0x48,0x8d,0x71,0x10] => some ⟨.lea .q .rsi {base := some .rcx, disp := 16}, 4⟩
  | [0x48,0x39,0xf0] => some ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩
  | [0x0f,0x82,0xca,0x01,0x00,0x00] => some ⟨.jcc .b 458, 6⟩
  | [0x4c,0x01,0xd6] => some ⟨.bin .add .q (.reg .rsi) (.reg .r10), 3⟩
  | [0x4c,0x01,0xd5] => some ⟨.bin .add .q (.reg .rbp) (.reg .r10), 3⟩
  | [0x48,0x8b,0x43,0x68] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 104}), 4⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x0f,0x84,0x95,0x01,0x00,0x00] => some ⟨.jcc .e 405, 6⟩
  | [0x48,0x8b,0x93,0xe0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 224}), 7⟩
  | [0x48,0x8b,0x83,0xd8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 216}), 7⟩
  | [0x49,0x39,0xc1] => some ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩
  | [0x73,0x03] => some ⟨.jcc .ae 3, 2⟩
  | [0x49,0x89,0xc1] => some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
  | [0x4c,0x8b,0x83,0x88,0x00,0x00,0x00] => some ⟨.mov .q (.reg .r8) (.mem {base := some .rbx, disp := 136}), 7⟩
  | [0x4c,0x8b,0x9b,0xc0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .r11) (.mem {base := some .rbx, disp := 192}), 7⟩
  | [0x73,0x17] => some ⟨.jcc .ae 23, 2⟩
  | [0x48,0x83,0xfa,0xff] => some ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩
  | [0x74,0x09] => some ⟨.jcc .e 9, 2⟩
  | [0x4c,0x39,0xea] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .r13), 3⟩
  | [0x0f,0x85,0x66,0x01,0x00,0x00] => some ⟨.jcc .ne 358, 6⟩
  | [0x4c,0x89,0xea] => some ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩
  | [0xe9,0x3e,0x01,0x00,0x00] => some ⟨.jmp (.rel 318), 5⟩
  | [0x4d,0x39,0xc8] => some ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩
  | [0x0f,0x83,0x8a,0x00,0x00,0x00] => some ⟨.jcc .ae 138, 6⟩
  | [0x4d,0x39,0xcb] => some ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩
  | [0x0f,0x82,0x4c,0x01,0x00,0x00] => some ⟨.jcc .b 332, 6⟩
  | [0x4c,0x39,0xc2] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩
  | [0x0f,0x85,0x3d,0x01,0x00,0x00] => some ⟨.jcc .ne 317, 6⟩
  | [0x4c,0x89,0xc2] => some ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩
  | [0x48,0x8b,0x43,0x48] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩
  | [0x48,0x0d,0x00,0x00,0x01,0x00] => some ⟨.bin .or .q (.reg .rax) (.imm 65536), 6⟩
  | [0x48,0x89,0x43,0x48] => some ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩
  | [0x48,0x8d,0x7b,0x68] => some ⟨.lea .q .rdi {base := some .rbx, disp := 104}, 4⟩
  | [0x49,0x83,0xfb,0xff] => some ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩
  | [0x0f,0x84,0x9b,0x00,0x00,0x00] => some ⟨.jcc .e 155, 6⟩
  | [0x48,0x8b,0x83,0xa0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 160}), 7⟩
  | [0x48,0x89,0x07] => some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩
  | [0x48,0x8b,0x83,0xa8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 168}), 7⟩
  | [0x48,0x89,0x47,0x08] => some ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x83,0xb0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 176}), 7⟩
  | [0x48,0x89,0x47,0x10] => some ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x83,0xb8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 184}), 7⟩
  | [0x48,0x89,0x47,0x18] => some ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x83,0xc0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 192}), 7⟩
  | [0x48,0x89,0x47,0x20] => some ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x83,0xc8,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 200}), 7⟩
  | [0x48,0x89,0x47,0x28] => some ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩
  | [0x48,0x8b,0x83,0xd0,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 208}), 7⟩
  | [0x48,0x89,0x47,0x30] => some ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩
  | [0x4d,0x39,0xdd] => some ⟨.bin .cmp .q (.reg .r13) (.reg .r11), 3⟩
  | [0x74,0x1e] => some ⟨.jcc .e 30, 2⟩
  | [0xeb,0x41] => some ⟨.jmp (.rel 65), 2⟩
  | [0x73,0x27] => some ⟨.jcc .ae 39, 2⟩
  | [0x4c,0x39,0xda] => some ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩
  | [0x0f,0x85,0xb7,0x00,0x00,0x00] => some ⟨.jcc .ne 183, 6⟩
  | [0x4c,0x89,0xda] => some ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩
  | [0x4d,0x39,0xc5] => some ⟨.bin .cmp .q (.reg .r13) (.reg .r8), 3⟩
  | [0x75,0x25] => some ⟨.jcc .ne 37, 2⟩
  | [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | [0x48,0x89,0x83,0xc0,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 192}) (.reg .rax), 7⟩
  | [0xeb,0x7f] => some ⟨.jmp (.rel 127), 2⟩
  | [0x74,0x7a] => some ⟨.jcc .e 122, 2⟩
  | [0x74,0x75] => some ⟨.jcc .e 117, 2⟩
  | [0x74,0x05] => some ⟨.jcc .e 5, 2⟩
  | [0xe9,0x8a,0x00,0x00,0x00] => some ⟨.jmp (.rel 138), 5⟩
  | [0x48,0x8d,0xbb,0xa0,0x00,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbx, disp := 160}, 7⟩
  | [0x48,0x89,0x0f] => some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rcx), 3⟩
  | [0x48,0xc7,0x47,0x08,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 0), 8⟩
  | [0x48,0xc7,0x47,0x10,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.imm 0), 8⟩
  | [0x48,0xc7,0x47,0x18,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.imm 0), 8⟩
  | [0x4c,0x89,0x6f,0x20] => some ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .r13), 4⟩
  | [0x48,0x8d,0x7f,0x08] => some ⟨.lea .q .rdi {base := some .rdi, disp := 8}, 4⟩
  | [0x49,0xc7,0xc2,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.reg .r10) (.imm 0), 7⟩
  | [0x42,0x0f,0xb6,0x44,0x15,0x00] => some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .r10}), 6⟩
  | [0x42,0x88,0x04,0x17] => some ⟨.mov .b (.mem {base := some .rdi, index := some .r10}) (.reg .rax), 4⟩
  | [0x49,0x39,0xca] => some ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩
  | [0x72,0xee] => some ⟨.jcc .b (-18), 2⟩
  | [0x48,0x01,0xcd] => some ⟨.bin .add .q (.reg .rbp) (.reg .rcx), 3⟩
  | [0x48,0x8d,0x7f,0x20] => some ⟨.lea .q .rdi {base := some .rdi, disp := 32}, 4⟩
  | [0x48,0xc7,0xc1,0x10,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rcx) (.imm 16), 7⟩
  | [0x4c,0x89,0x8b,0xd8,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 216}) (.reg .r9), 7⟩
  | [0x48,0x89,0x93,0xe0,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rbx, disp := 224}) (.reg .rdx), 7⟩
  | [0x48,0xc7,0xc0,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.imm 0), 7⟩
  | [0xeb,0x10] => some ⟨.jmp (.rel 16), 2⟩
  | [0x48,0xc7,0xc0,0x0a,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.imm 10), 7⟩
  | [0xeb,0x07] => some ⟨.jmp (.rel 7), 2⟩
  | [0x48,0xc7,0xc0,0x09,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.imm 9), 7⟩
  | [0x49,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩
  | [0x49,0x89,0x74,0x24,0x08] => some ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rsi), 5⟩
  | [0x48,0xc7,0xc0,0x02,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.imm 2), 7⟩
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

end Quic.FrameNewCid.X86_64
