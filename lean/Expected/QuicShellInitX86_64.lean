import X86.Semantics
import Expected.QuicShellInitContract

namespace Quic.ShellInit.X86_64

open Quic.ShellSockaddr (Address TraceEvent Within Span Apart OS)
open Quic.Put24.Contract (Profile Load)
open Quic.ShellInit.Registered

open X86

private def mem (base : GPR) (offset : Int := 0) : X86.Operand :=
  .mem { base := some base, disp := offset }

def profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def bytes (_os : OS) : List UInt8 :=
  [0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x81, 0x3f, 0xb0, 0x00, 0x00, 0x00,
   0x72, 0x0d, 0x48, 0xc7, 0x47, 0x08, 0x00, 0x00, 0x00, 0x00, 0xb8, 0x00,
   0x00, 0x00, 0x00, 0xc3]

def decode : List UInt8 → Option Instr
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0x48 :: 0x81 :: 0x3f :: 0xb0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (mem .rdi) (.imm 176), 7⟩
  | 0x72 :: 0x0d :: _ => some ⟨.jcc .b 13, 2⟩
  | 0x48 :: 0xc7 :: 0x47 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .rdi 8) (.imm 0), 8⟩
  | 0xb8 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def image (os : OS) (base : Address) (m : Mem) : List UInt8 :=
  (List.range (bytes os).length).map fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))

def fetch (os : OS) (base : Address) (s : Cpu) : Option Instr :=
  decode ((image os base s.mem).drop (s.rip - base).toNat)

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip, (match i.op with
    | .movx _ _ size _ (.mem a) | .mov size _ (.mem a) | .bin .cmp size (.mem a) _ => some (a.addr s next, size.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none),
    match i.op with
    | .mov size (.mem a) _ => some (a.addr s next, size.bytes)
    | _ => none)

inductive Fetched (os : OS) (base : Address) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched os base s [] s
  | next {s t : Cpu} {i : Instr} {trace : List TraceEvent}
      (running : s.ms = none) (instruction : fetch os base s = some i)
      (remaining : Fetched os base (step i s) trace t) :
      Fetched os base s (observe s i :: trace) t

structure Entry (os : OS) (base : Address) (extent : Nat) (s : Cpu) : Prop where
  geometry : Region s.regs.rdi extent base (bytes os).length s.regs.rsp 8
  size : (s.mem.readSize .q s.regs.rdi).toNat = extent
  image : image os base s.mem = bytes os
  pc : s.rip = base
  running : s.ms = none
  stack : s.regs.rsp.toNat % 16 = 8
  stackExtent : Span s.regs.rsp 8
  canonicalCode : ∀ p, Within base (bytes os).length p → canonical p = true
  canonicalContext : ∀ p, Within s.regs.rdi extent p → canonical p = true
  stackNoWrap : s.regs.rsp.toNat + 8 < 2^64
  canonicalExit : canonical (s.regs.rsp + 8) = true
  canonicalStack : ∀ p, Within s.regs.rsp 8 p → canonical p = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧
  t.regs = {s.regs with rsp := s.regs.rsp + 8, rax := t.regs.rax} ∧
  t.ms = none ∧ ambient t = ambient s

def plan (short : Bool) : List Site :=
  [⟨0, 5, .none⟩, ⟨5, 7, .header⟩, ⟨12, 2, .none⟩] ++
  (if short then [] else [⟨14, 8, .count⟩, ⟨22, 5, .none⟩]) ++
  [⟨27, 1, .saved false 0 8⟩]


end Quic.ShellInit.X86_64
