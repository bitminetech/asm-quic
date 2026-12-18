import Expected.QuicOnResetStreamLinked
import Expected.QuicHeapFreeX86

namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered

abbrev bytes := Quic.HeapFree.X86_64.bytes
abbrev addr := Quic.HeapFree.X86_64.addr

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x48,0x89,0xfb] => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x48,0x89,0xd5] => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | [0x49,0x89,0xf4] => some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩
  | [0xe8,0xae,0xfb,0xff,0xff] => some ⟨.call (.rel (-1106)), 5⟩
  | [0x48,0x8b,0x7d,0x08] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 8}), 4⟩
  | [0x48,0x85,0xff] => some ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩
  | [0x74,0x7a] => some ⟨.jcc .e 122, 2⟩
  | [0x48,0x01,0xdf] => some ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0xf7,0x47,0x30,0x00,0x01,0x00,0x00] => some ⟨.bin .test .q (.mem {base := some .rdi, disp := 48}) (.imm 256), 8⟩
  | [0x75,0x6d] => some ⟨.jcc .ne 109, 2⟩
  | [0x49,0x8b,0x34,0x24] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩
  | [0x48,0x01,0xde] => some ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩
  | [0x49,0x8d,0x54,0x24,0x18] => some ⟨.lea .q .rdx {base := some .r12, disp := 24}, 5⟩
  | [0x48,0x89,0xe9] => some ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩
  | [0xe8,0xb4,0xfc,0xff,0xff] => some ⟨.call (.rel (-844)), 5⟩
  | [0x48,0x83,0x7d,0x00,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 0), 5⟩
  | [0x75,0x52] => some ⟨.jcc .ne 82, 2⟩
  | [0x49,0x8b,0x4c,0x24,0x10] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩
  | [0x48,0x89,0x4f,0x38] => some ⟨.mov .q (.mem {base := some .rdi, disp := 56}) (.reg .rcx), 4⟩
  | [0x49,0x8b,0x44,0x24,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 24}), 5⟩
  | [0x48,0x89,0xc1] => some ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
  | [0x48,0x2b,0x8f,0x38,0x01,0x00,0x00] => some ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 312}), 7⟩
  | [0x48,0x01,0x8e,0x60,0x08,0x00,0x00] => some ⟨.bin .add .q (.mem {base := some .rsi, disp := 2144}) (.reg .rcx), 7⟩
  | [0x48,0x89,0x87,0x38,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rdi, disp := 312}) (.reg .rax), 7⟩
  | [0x48,0x8b,0x47,0x30] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩
  | [0x48,0x0d,0x08,0x01,0x00,0x00] => some ⟨.bin .or .q (.reg .rax) (.imm 264), 6⟩
  | [0x48,0x83,0xe0,0xfb] => some ⟨.bin .and .q (.reg .rax) (.imm (-5)), 4⟩
  | [0x48,0x89,0x47,0x30] => some ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩
  | [0x48,0x89,0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x48,0x8d,0x75,0x08] => some ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩
  | [0xe8,0x1b,0xf7,0xff,0xff] => some ⟨.call (.rel (-2277)), 5⟩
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

end Quic.OnResetStream.X86_64
