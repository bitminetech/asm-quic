import Expected.QuicSendVNLinked
import Expected.QuicRandomX86Entry
import Expected.QuicHeapFreeX86

namespace Quic.SendVN.X86_64

open X86
open Quic.Random (View offset)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.SendVN.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x83,0xec,0x58] => some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | [0x48,0x89,0xfd] => some ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩
  | [0x49,0x89,0xf4] => some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩
  | [0x4c,0x8b,0x6d,0x08] => some ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 8}), 4⟩
  | [0x4c,0x03,0x6d,0x18] => some ⟨.bin .add .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩
  | [0x49,0x83,0xc5,0x0b] => some ⟨.bin .add .q (.reg .r13) (.imm 11), 4⟩
  | [0x49,0x8d,0x75,0x47] => some ⟨.lea .q .rsi {base := some .r13, disp := 71}, 4⟩
  | [0x48,0x83,0xe6,0xf8] => some ⟨.bin .and .q (.reg .rsi) (.imm (-8)), 4⟩
  | [0xbf,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩
  | [0x48,0x89,0x7c,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩
  | [0x48,0x89,0x74,0x24,0x38] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩
  | [0x49,0x8b,0x7e,0x08] => some ⟨.mov .q (.reg .rdi) (.mem {base := some .r14, disp := 8}), 4⟩
  | [0x48,0x8d,0x74,0x24,0x30] => some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x40] => some ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩
  | [0xe8,0x96,0x2c,0xff,0xff] => some ⟨.call (.rel (-54122)), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x0f,0x85,0x16,0x01,0x00,0x00] => some ⟨.jcc .ne 278, 6⟩
  | [0x48,0x8b,0x44,0x24,0x40] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 64}), 5⟩
  | [0x49,0x03,0x46,0x08] => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩
  | [0x48,0x89,0x04,0x24] => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩
  | [0x49,0x8b,0x4c,0x24,0x10] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩
  | [0x48,0x89,0x48,0x10] => some ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩
  | [0x48,0x8d,0x78,0x18] => some ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩
  | [0x49,0x8d,0x74,0x24,0x18] => some ⟨.lea .q .rsi {base := some .r12, disp := 24}, 5⟩
  | [0xba,0x20,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x24] => some ⟨.jcc .ne 36, 2⟩
  | [0x48,0x89,0x54,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x4c,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩
  | [0x48,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0x36,0x28,0xff,0xff] => some ⟨.call (.rel (-55242)), 5⟩
  | [0x48,0x8b,0x54,0x24,0x20] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x8b,0x04,0x24] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩
  | [0x4c,0x89,0x68,0x38] => some ⟨.mov .q (.mem {base := some .rax, disp := 56}) (.reg .r13), 4⟩
  | [0x48,0x8d,0x78,0x40] => some ⟨.lea .q .rdi {base := some .rax, disp := 64}, 4⟩
  | [0x48,0x89,0x7c,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdi), 5⟩
  | [0xbe,0x01,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
  | [0xe8,0x57,0x2a,0xff,0xff] => some ⟨.call (.rel (-54697)), 5⟩
  | [0x48,0x8b,0x44,0x24,0x08] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x80,0x08,0x80] => some ⟨.bin .or .b (.mem {base := some .rax}) (.imm (-128)), 3⟩
  | [0xc7,0x40,0x01,0x00,0x00,0x00,0x00] => some ⟨.mov .d (.mem {base := some .rax, disp := 1}) (.imm 0), 7⟩
  | [0x48,0x8b,0x55,0x18] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 24}), 4⟩
  | [0x88,0x50,0x05] => some ⟨.mov .b (.mem {base := some .rax, disp := 5}) (.reg .rdx), 3⟩
  | [0x48,0x8d,0x78,0x06] => some ⟨.lea .q .rdi {base := some .rax, disp := 6}, 4⟩
  | [0x48,0x8b,0x75,0x10] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 16}), 4⟩
  | [0xe8,0xc6,0x27,0xff,0xff] => some ⟨.call (.rel (-55354)), 5⟩
  | [0x48,0x8b,0x55,0x08] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩
  | [0x88,0x10] => some ⟨.mov .b (.mem {base := some .rax}) (.reg .rdx), 2⟩
  | [0x48,0x8d,0x78,0x01] => some ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩
  | [0x48,0x8b,0x75,0x00] => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp}), 4⟩
  | [0xe8,0x81,0x27,0xff,0xff] => some ⟨.call (.rel (-55423)), 5⟩
  | [0xc7,0x00,0x00,0x00,0x00,0x01] => some ⟨.mov .d (.mem {base := some .rax}) (.imm 16777216), 6⟩
  | [0x48,0x83,0xc4,0x58] => some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | _ => none

def copyPC (base : Val) := base - 55088
def actionPC (base : Val) := base - 54048
def randomPC (base : Val) := base - 54496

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
    | .bin .or .b (.mem ea) _ => [(.read,ea.addr s nr,1),(.write,ea.addr s nr,1)]
    | .bin .add .q _ (.mem ea) => [(.read,ea.addr s nr,8)]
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

end Quic.SendVN.X86_64
