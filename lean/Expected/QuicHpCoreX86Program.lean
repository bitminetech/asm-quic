import Expected.QuicHpCoreLinked
import Expected.QuicRandomX86Entry
import Expected.QuicHeapFreeX86

namespace Quic.HpCore.X86_64

open X86
open Quic.Random (View offset)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HpCore.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x81,0xec,0x88,0x00,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩
  | [0x48,0x89,0xd5] => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | [0x48,0x8b,0x06] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | [0x48,0x8b,0x4e,0x08] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩
  | [0x48,0x89,0x44,0x24,0x70] => some ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩
  | [0x48,0x89,0x4c,0x24,0x78] => some ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rcx), 5⟩
  | [0xb8,0x10,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rax) (.imm 16), 5⟩
  | [0x48,0x89,0x44,0x24,0x30] => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
  | [0x48,0xc7,0x44,0x24,0x20,0x28,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 40), 9⟩
  | [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩
  | [0x48,0xc7,0x44,0x24,0x38,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩
  | [0x48,0xc7,0x44,0x24,0x40,0x00,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩
  | [0x48,0xc7,0x44,0x24,0x48,0x28,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 40), 9⟩
  | [0x48,0x8d,0x74,0x24,0x70] => some ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩
  | [0x48,0x8d,0x54,0x24,0x20] => some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩
  | [0x48,0x8d,0x4c,0x24,0x48] => some ⟨.lea .q .rcx {base := some .rsp, disp := 72}, 5⟩
  | [0xe8,0x80,0x26,0x01,0x00] => some ⟨.call (.rel 75392), 5⟩
  | [0x48,0x85,0xc0] => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | [0x75,0x12] => some ⟨.jcc .ne 18, 2⟩
  | [0x4c,0x8b,0x44,0x24,0x60] => some ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 96}), 5⟩
  | [0x48,0x8b,0x4c,0x24,0x68] => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 104}), 5⟩
  | [0x4c,0x89,0x45,0x00] => some ⟨.mov .q (.mem {base := some .rbp}) (.reg .r8), 4⟩
  | [0x48,0x89,0x4d,0x08] => some ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.reg .rcx), 4⟩
  | [0x48,0x81,0xc4,0x88,0x00,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩
  | [0x41,0x5f] => some ⟨.pop .q (.reg .r15), 2⟩
  | [0x41,0x5e] => some ⟨.pop .q (.reg .r14), 2⟩
  | [0x41,0x5d] => some ⟨.pop .q (.reg .r13), 2⟩
  | [0x41,0x5c] => some ⟨.pop .q (.reg .r12), 2⟩
  | [0x5d] => some ⟨.pop .q (.reg .rbp), 1⟩
  | [0x5b] => some ⟨.pop .q (.reg .rbx), 1⟩
  | [0xc3] => some ⟨.ret, 1⟩
  | [0xe8,0x60,0x5a,0xff,0xff] => some ⟨.call (.rel (-42400)), 5⟩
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

end Quic.HpCore.X86_64
