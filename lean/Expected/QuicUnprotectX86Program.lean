import Expected.QuicUnprotectLinked
import Expected.QuicRandomX86Entry
import Expected.QuicHeapFreeX86

namespace Quic.Unprotect.X86_64

open X86
open Quic.Random (View offset)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Unprotect.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x83,0xec,0x38] => some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
  | [0x48,0x89,0xfb] => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | [0x48,0x89,0xf5] => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | [0x49,0x89,0xd4] => some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
  | [0x49,0x89,0xcd] => some ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩
  | [0x4c,0x89,0x44,0x24,0x08] => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩
  | [0xb8,0x03,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 3), 5⟩
  | [0x4c,0x89,0xe9] => some ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩
  | [0x48,0x83,0xe9,0x14] => some ⟨.bin .sub .q (.reg .rcx) (.imm 20), 4⟩
  | [0x0f,0x82,0xea,0x00,0x00,0x00] => some ⟨.jcc .b 234, 6⟩
  | [0x49,0x39,0xcc] => some ⟨.bin .cmp .q (.reg .r12) (.reg .rcx), 3⟩
  | [0x0f,0x87,0xe1,0x00,0x00,0x00] => some ⟨.jcc .a 225, 6⟩
  | [0x48,0x8b,0x4c,0x24,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x48,0x8d,0xb9,0x28,0x0d,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rcx, disp := 3368}, 7⟩
  | [0x4a,0x8d,0x74,0x25,0x04] => some ⟨.lea .q .rsi {base := some .rbp, index := some .r12, disp := 4}, 5⟩
  | [0xba,0x10,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x24] => some ⟨.jcc .ne 36, 2⟩
  | [0x48,0x89,0x54,0x24,0x20] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x4c,0x24,0x28] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩
  | [0x48,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0xcd,0xed,0xff,0xff] => some ⟨.call (.rel (-4659)), 5⟩
  | [0x48,0x8b,0x54,0x24,0x20] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩
  | [0x48,0x8b,0x44,0x24,0x28] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x8d,0x7b,0x20] => some ⟨.lea .q .rdi {base := some .rbx, disp := 32}, 4⟩
  | [0x48,0x8d,0xb1,0x28,0x0d,0x00,0x00] => some ⟨.lea .q .rsi {base := some .rcx, disp := 3368}, 7⟩
  | [0x48,0x8d,0x91,0x38,0x0d,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rcx, disp := 3384}, 7⟩
  | [0xe8,0x3d,0xfb,0xff,0xff] => some ⟨.call (.rel (-1219)), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x75,0x73] => some ⟨.jcc .ne 115, 2⟩
  | [0x0f,0xb6,0x45,0x00] => some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩
  | [0x32,0x81,0x38,0x0d,0x00,0x00] => some ⟨.bin .xor .b (.reg .rax) (.mem {base := some .rcx, disp := 3384}), 6⟩
  | [0x83,0xe0,0x03] => some ⟨.bin .and .d (.reg .rax) (.imm 3), 3⟩
  | [0xff,0xc0] => some ⟨.un .inc .d (.reg .rax), 2⟩
  | [0x48,0x89,0x44,0x24,0x18] => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | [0x4c,0x8b,0x5c,0x24,0x08] => some ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩
  | [0x49,0x8d,0xbb,0x28,0x0d,0x00,0x00] => some ⟨.lea .q .rdi {base := some .r11, disp := 3368}, 7⟩
  | [0x48,0x8d,0x77,0x08] => some ⟨.lea .q .rsi {base := some .rdi, disp := 8}, 4⟩
  | [0x49,0x8d,0x93,0x38,0x0d,0x00,0x00] => some ⟨.lea .q .rdx {base := some .r11, disp := 3384}, 7⟩
  | [0x48,0x8b,0x44,0x24,0x18] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩
  | [0x48,0x89,0x06] => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | [0x48,0x89,0x07] => some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩
  | [0x4d,0x89,0xe2] => some ⟨.mov .q (.reg .r10) (.reg .r12), 3⟩
  | [0x42,0x8b,0x44,0x15,0x00] => some ⟨.mov .d (.reg .rax) (.mem {base := some .rbp, index := some .r10}), 5⟩
  | [0x89,0x47,0x01] => some ⟨.mov .d (.mem {base := some .rdi, disp := 1}) (.reg .rax), 3⟩
  | [0xe8,0x49,0xfc,0xff,0xff] => some ⟨.call (.rel (-951)), 5⟩
  | [0x41,0x8b,0x83,0x29,0x0d,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.mem {base := some .r11, disp := 3369}), 7⟩
  | [0x42,0x89,0x44,0x15,0x00] => some ⟨.mov .d (.mem {base := some .rbp, index := some .r10}) (.reg .rax), 5⟩
  | [0x41,0x0f,0xb6,0x83,0x28,0x0d,0x00,0x00] => some ⟨.movx .zero .d .b .rax (.mem {base := some .r11, disp := 3368}), 8⟩
  | [0x88,0x45,0x00] => some ⟨.mov .b (.mem {base := some .rbp}) (.reg .rax), 3⟩
  | [0xb8,0x00,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
  | [0x48,0x83,0xc4,0x38] => some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | _ => none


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
    | .bin .xor .b _ (.mem ea) | .movx .zero .d .b _ (.mem ea) => [(.read,ea.addr s nr,1)]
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

end Quic.Unprotect.X86_64
