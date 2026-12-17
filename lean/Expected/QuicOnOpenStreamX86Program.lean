import Expected.QuicOnOpenStreamLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x48,0x83,0xec,0x48] => some ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩
  | [0x48,0x89,0x3c,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩
  | [0x48,0x89,0xf3] => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | [0x48,0x89,0xd5] => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | [0x48,0x8d,0x77,0x10] => some ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x54,0x24,0x08] => some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  | [0xe8,0x4f,0x4a,0xff,0xff] => some ⟨.call (.rel (-46513)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x74,0x41] => some ⟨.jcc .e 65, 2⟩
  | [0x48,0x83,0x7c,0x03,0x08,0x02] => some ⟨.bin .cmp .q (.mem {base := some .rbx, index := some .rax, disp := 8}) (.imm 2), 6⟩
  | [0x75,0x39] => some ⟨.jcc .ne 57, 2⟩
  | [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff] => some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | [0x48,0x89,0x44,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x0c,0x24] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
  | [0x48,0x8b,0x49,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 24}), 4⟩
  | [0x48,0x89,0x4c,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩
  | [0x48,0x8d,0x74,0x24,0x08] => some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
  | [0xe8,0xb7,0xfc,0xff,0xff] => some ⟨.call (.rel (-841)), 5⟩
  | [0x85,0xc0] => some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
  | [0x75,0x0f] => some ⟨.jcc .ne 15, 2⟩
  | [0xe8,0x26,0xff,0xff,0xff] => some ⟨.call (.rel (-218)), 5⟩
  | [0xeb,0x49] => some ⟨.jmp (.rel 73), 2⟩
  | [0xbf,0x06,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩
  | [0xbe,0x28,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 40), 5⟩
  | [0x48,0x89,0x7c,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩
  | [0x48,0x89,0x74,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩
  | [0x48,0x89,0xef] => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | [0x48,0x8d,0x74,0x24,0x20] => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x30] => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | [0xe8,0x1e,0x49,0xff,0xff] => some ⟨.call (.rel (-46818)), 5⟩
  | [0x75,0x1e] => some ⟨.jcc .ne 30, 2⟩
  | [0x48,0x8b,0x44,0x24,0x30] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩
  | [0x48,0x01,0xe8] => some ⟨.bin .add .q (.reg .rax) (.reg .rbp), 3⟩
  | [0x48,0x8b,0x51,0x10] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 16}), 4⟩
  | [0x48,0x89,0x50,0x18] => some ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rdx), 4⟩
  | [0x48,0x8b,0x51,0x18] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 24}), 4⟩
  | [0x48,0x89,0x50,0x20] => some ⟨.mov .q (.mem {base := some .rax, disp := 32}) (.reg .rdx), 4⟩
  | [0x31,0xc0] => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | [0x48,0x83,0xc4,0x48] => some ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩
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
    | .bin .cmp size (.mem ea) _
    | .bin _ size _ (.mem ea) | .imulr size _ (.mem ea) _
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

end Quic.OnOpenStream.X86_64
