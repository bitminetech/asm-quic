import Expected.QuicInitialInstallLinked
import Expected.QuicRandomX86Entry
import Expected.QuicHeapFreeX86

namespace Quic.InitialInstall.X86_64

open X86
open Quic.Random (View offset)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.InitialInstall.Registered

abbrev addr := Quic.HeapFree.X86_64.addr

set_option maxRecDepth 10000

def decode : List UInt8 → Option Instr
  | [0x53] => some ⟨.push .q (.reg .rbx), 1⟩
  | [0x55] => some ⟨.push .q (.reg .rbp), 1⟩
  | [0x41,0x54] => some ⟨.push .q (.reg .r12), 2⟩
  | [0x41,0x55] => some ⟨.push .q (.reg .r13), 2⟩
  | [0x41,0x56] => some ⟨.push .q (.reg .r14), 2⟩
  | [0x41,0x57] => some ⟨.push .q (.reg .r15), 2⟩
  | [0x48,0x81,0xec,0x98,0x00,0x00,0x00] => some ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩
  | [0x48,0x89,0xfe] => some ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩
  | [0x48,0x8d,0x7c,0x24,0x20] => some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩
  | [0xe8,0xd2,0x3e,0xff,0xff] => some ⟨.call (.rel (-49454)), 5⟩
  | [0x48,0x8d,0xab,0x58,0x01,0x00,0x00] => some ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩
  | [0x4c,0x8d,0x64,0x24,0x20] => some ⟨.lea .q .r12 {base := some .rsp, disp := 32}, 5⟩
  | [0x4c,0x8d,0x6c,0x24,0x50] => some ⟨.lea .q .r13 {base := some .rsp, disp := 80}, 5⟩
  | [0x4c,0x89,0xe6] => some ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩
  | [0x48,0x83,0x7b,0x10,0x00] => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | [0x75,0x03] => some ⟨.jcc .ne 3, 2⟩
  | [0x4c,0x89,0xee] => some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩
  | [0x48,0x8d,0xbd,0x10,0x01,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbp, disp := 272}, 7⟩
  | [0xba,0x30,0x00,0x00,0x00] => some ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩
  | [0x48,0x89,0xf9] => some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩
  | [0x48,0x09,0xf1] => some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩
  | [0xf6,0xc1,0x07] => some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩
  | [0x75,0x33] => some ⟨.jcc .ne 51, 2⟩
  | [0x48,0x89,0x94,0x24,0x80,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩
  | [0x48,0x8d,0x0c,0x17] => some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩
  | [0x48,0x89,0x8c,0x24,0x88,0x00,0x00,0x00] => some ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩
  | [0x48,0x8d,0x94,0x24,0x80,0x00,0x00,0x00] => some ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩
  | [0xe8,0xbc,0x32,0xff,0xff] => some ⟨.call (.rel (-52548)), 5⟩
  | [0x48,0x8b,0x94,0x24,0x80,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩
  | [0x48,0x8b,0x84,0x24,0x88,0x00,0x00,0x00] => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩
  | [0xeb,0x08] => some ⟨.jmp (.rel 8), 2⟩
  | [0x48,0x89,0xd1] => some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
  | [0xf3,0xa4] => some ⟨.repstrop .rep .movs .b, 2⟩
  | [0x48,0x89,0xf8] => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | [0x48,0x8d,0xbd,0x40,0x01,0x00,0x00] => some ⟨.lea .q .rdi {base := some .rbp, disp := 320}, 7⟩
  | [0xe8,0x5d,0x32,0xff,0xff] => some ⟨.call (.rel (-52643)), 5⟩
  | [0x48,0x83,0x4d,0x00,0x03] => some ⟨.bin .or .q (.mem {base := some .rbp}) (.imm 3), 5⟩
  | [0x48,0x81,0xc4,0x98,0x00,0x00,0x00] => some ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩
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
    | .bin .or .q (.mem ea) _ => [(.read,ea.addr s nr,8),(.write,ea.addr s nr,8)]
    | .bin .cmp .q (.mem ea) _ => [(.read,ea.addr s nr,8)]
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

end Quic.InitialInstall.X86_64
