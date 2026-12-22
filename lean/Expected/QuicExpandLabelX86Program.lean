import Expected.QuicExpandLabelLinked
import Expected.QuicRandomX86Entry
import Expected.QuicHeapFreeX86

namespace Quic.ExpandLabel.X86_64

open X86
open Quic.Random (View offset)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.ExpandLabel.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x81,0xec,0x08,0x02,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 520), 7⟩
  | [0x48,0x89,0xfb] => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf5] => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | [0x49,0x89,0xd4] => some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x49,0x89,0xcd] => some ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩
  | [0x4c,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩
  | [0x4c,0x89,0x4c,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩
  | [0x4c,0x89,0x54,0x24,0x10] => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r10), 5⟩
  | [0xb8,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 32), 5⟩
  | [0x48,0x89,0x44,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x38,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩
  | [0x48,0x8b,0x03] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx}), 3⟩
  | [0x48,0x8b,0x4b,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 8}), 4⟩
  | [0x48,0x89,0x44,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
  | [0x48,0x89,0x4c,0x24,0x40] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩
  | [0x48,0x8b,0x43,0x10] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}), 4⟩
  | [0x48,0x8b,0x4b,0x18] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 24}), 4⟩
  | [0x48,0x89,0x44,0x24,0x48] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩
  | [0x48,0x89,0x4c,0x24,0x50] => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩
  | [0x48,0x8d,0x44,0x24,0x70] => some ⟨.lea .q .rax {base := some .rsp, disp := 112}, 5⟩
  | [0x48,0x89,0x44,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | [0x48,0x8b,0x4c,0x24,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x89,0xca] => some ⟨.mov .d (.reg .rdx) (.reg .rcx), 2⟩
  | [0xc1,0xea,0x08] => some ⟨.shift .shr .d (.reg .rdx) (.imm8 8), 3⟩
  | [0x88,0x10] => some ⟨.mov .b (.mem {base := some .rax}) (.reg .rdx), 2⟩
  | [0x88,0x48,0x01] => some ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rcx), 3⟩
  | [0x41,0x8d,0x54,0x24,0x06] => some ⟨.lea .d .rdx {base := some .r12, disp := 6}, 5⟩
  | [0x88,0x50,0x02] => some ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.reg .rdx), 3⟩
  | [0x48,0xba,0x74,0x6c,0x73,0x31,0x33,0x20,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.imm 35404245068916), 10⟩
  | [0x48,0x89,0x50,0x03] => some ⟨.mov .q (.mem {base := some .rax, disp := 3}) (.reg .rdx), 4⟩
  | [0x48,0x8d,0x78,0x09] => some ⟨.lea .q .rdi {base := some .rax, disp := 9}, 4⟩
  | [0x48,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | [0x4c,0x89,0xe2] => some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x33] => some ⟨.jcc .ne 51, 2⟩
  | [0x48,0x89,0x94,0x24,0xf0,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 496}) (.reg .rdx), 8⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x8c,0x24,0xf8,0x01,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 504}) (.reg .rcx), 8⟩
  | [0x48,0x8d,0x94,0x24,0xf0,0x01,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rsp, disp := 496}, 8⟩
  | [0xe8,0x81,0xf6,0xff,0xff] => some ⟨.call (.rel (-2431)), 5⟩
  | [0x48,0x8b,0x94,0x24,0xf0,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 496}), 8⟩
  | [0x48,0x8b,0x84,0x24,0xf8,0x01,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 504}), 8⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x8b,0x0c,0x24] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩
  | [0x88,0x08] => some ⟨.mov .b (.mem {base := some .rax}) (.reg .rcx), 2⟩
  | [0x48,0x8d,0x78,0x01] => some ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩
  | [0x4c,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | [0x48,0x8b,0x14,0x24] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
  | [0xe8,0x2a,0xf6,0xff,0xff] => some ⟨.call (.rel (-2518)), 5⟩
  | [0x48,0x2b,0x44,0x24,0x18] => some ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x89,0x44,0x24,0x68] => some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩
  | [0x48,0xc7,0x44,0x24,0x58,0x68,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 104), 9⟩
  | [0x48,0xc7,0x44,0x24,0x60,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩
  | [0x48,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x89,0x84,0x24,0xc0,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.reg .rax), 8⟩
  | [0x48,0xc7,0x84,0x24,0xc8,0x00,0x00,0x00,0xd0,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 200}) (.imm 208), 12⟩
  | [0x48,0xc7,0x84,0x24,0x98,0x01,0x00,0x00,0x58,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 408}) (.imm 88), 12⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x74,0x24,0x58] => some ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩
  | [0x48,0x8d,0x94,0x24,0xc0,0x00,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rsp, disp := 192}, 8⟩
  | [0x48,0x8d,0x8c,0x24,0xc8,0x00,0x00,0x00] => some ⟨.lea .q .rcx {base := some .rsp, disp := 200}, 8⟩
  | [0x4c,0x8d,0x84,0x24,0x98,0x01,0x00,0x00] => some ⟨.lea .q .r8 {base := some .rsp, disp := 408}, 8⟩
  | [0xe8,0x28,0x27,0x01,0x00] => some ⟨.call (.rel 75560), 5⟩
  | [0xe8,0x08,0x5b,0xff,0xff] => some ⟨.call (.rel (-42232)), 5⟩
  | [0x48,0x8b,0x7c,0x24,0x10] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩
  | [0x48,0x8d,0xb4,0x24,0xb0,0x01,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rsp, disp := 432}, 8⟩
  | [0x48,0x8b,0x54,0x24,0x08] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0xe8,0x6a,0xf5,0xff,0xff] => some ⟨.call (.rel (-2710)), 5⟩
  | [0x48,0x81,0xc4,0x08,0x02,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 520), 7⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | _ => none

def copyPC (base : Val) := base - 2224
def hmacPC (win : Bool) (base : Val) := if win then base - 42096 else base + 75696

def width (off : Nat) : Nat :=
  (((x86Sites ++ [(x86Image false).length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))

def observe (s : Cpu) (i : Instr) : Event :=
  let nr := s.rip + BitVec.ofNat 64 i.len
  ⟨s.rip,i.len,match i.op with
    | .call _ | .push .q _ => [(.write,s.regs.rsp-8,8)]
    | .mov size (.mem ea) _ => [(.write,ea.addr s nr,size.bytes)]
    | .mov size _ (.mem ea) => [(.read,ea.addr s nr,size.bytes)]
    | .bin .or .b (.mem ea) _ => [(.read,ea.addr s nr,1),(.write,ea.addr s nr,1)]
    | .bin .sub .q _ (.mem ea) => [(.read,ea.addr s nr,8)]
    | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then [] else [(.read,s.regs.rsi,1),(.write,s.regs.rdi,1)]
    | .ret | .pop .q _ => [(.read,s.regs.rsp,8)]
    | _ => []⟩

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

end Quic.ExpandLabel.X86_64
