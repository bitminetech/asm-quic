import X86.Semantics
import Expected.QuicPersistentCongestionReference
import Requirements.QuicCCLost

namespace Quic.PersistentCongestion.X86_64

open X86
open Quic.CCLost (Apart AlignedExtent connectionSize relativeAddress TraceEvent)

/-- Independently measured in all three x86-64 target runners. -/
def bytes : List UInt8 :=
  [0x48,0x8b,0x87,0xe8,0x08,0x00,0x00, 0x48,0x89,0xc2, 0x48,0xc1,0xea,0x3e,
   0x75,0x59, 0x48,0xc1,0xe0,0x02, 0x48,0x3d,0xe8,0x03,0x00,0x00, 0x73,0x05,
   0xb8,0xe8,0x03,0x00,0x00, 0x48,0x03,0x87,0xe0,0x08,0x00,0x00, 0x72,0x3f,
   0x48,0x03,0x87,0x30,0x08,0x00,0x00, 0x72,0x36, 0x48,0x89,0xc2, 0x48,0x01,0xc0,
   0x72,0x2e, 0x48,0x01,0xd0, 0x72,0x29, 0x48,0x3b,0x06, 0x73,0x24,
   0x48,0x8b,0x87,0xd0,0x08,0x00,0x00, 0x48,0xc7,0x87,0xb8,0x08,0x00,0x00,0x60,0x09,0x00,0x00,
   0x48,0xc7,0x87,0xc8,0x08,0x00,0x00,0x00,0x00,0x00,0x00, 0x48,0x89,0x87,0xd8,0x08,0x00,0x00,
   0x31,0xc0, 0xc3]

private def connField (off : Int) : Operand := .mem {base := some .rdi, disp := off}

/-- The reviewed local decoder for the instructions reachable from this leaf. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x87 :: 0xe8 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rax) (connField 0x8e8), 7⟩
  | 0x48 :: 0x89 :: 0xc2 :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
  | 0x48 :: 0xc1 :: 0xea :: 0x3e :: _ => some ⟨.shift .shr .q (.reg .rdx) (.imm8 62), 4⟩
  | 0x75 :: 0x59 :: _ => some ⟨.jcc .ne 89, 2⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x02 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩
  | 0x48 :: 0x3d :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .cmp .q (.reg .rax) (.imm 1000), 6⟩
  | 0x73 :: 0x05 :: _ => some ⟨.jcc .ae 5, 2⟩
  | 0xb8 :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1000), 5⟩
  | 0x48 :: 0x03 :: 0x87 :: 0xe0 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .add .q (.reg .rax) (connField 0x8e0), 7⟩
  | 0x72 :: 0x3f :: _ => some ⟨.jcc .b 63, 2⟩
  | 0x48 :: 0x03 :: 0x87 :: 0x30 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.bin .add .q (.reg .rax) (connField 0x830), 7⟩
  | 0x72 :: 0x36 :: _ => some ⟨.jcc .b 54, 2⟩
  | 0x48 :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .rax), 3⟩
  | 0x72 :: 0x2e :: _ => some ⟨.jcc .b 46, 2⟩
  | 0x48 :: 0x01 :: 0xd0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩
  | 0x72 :: 0x29 :: _ => some ⟨.jcc .b 41, 2⟩
  | 0x48 :: 0x3b :: 0x06 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x73 :: 0x24 :: _ => some ⟨.jcc .ae 36, 2⟩
  | 0x48 :: 0x8b :: 0x87 :: 0xd0 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (.reg .rax) (connField 0x8d0), 7⟩
  | 0x48 :: 0xc7 :: 0x87 :: 0xb8 :: 0x08 :: 0x00 :: 0x00 :: 0x60 :: 0x09 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (connField 0x8b8) (.imm 2400), 11⟩
  | 0x48 :: 0xc7 :: 0x87 :: 0xc8 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (connField 0x8c8) (.imm 0), 11⟩
  | 0x48 :: 0x89 :: 0x87 :: 0xd8 :: 0x08 :: 0x00 :: 0x00 :: _ =>
    some ⟨.mov .q (connField 0x8d8) (.reg .rax), 7⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryImage (base : Word) (m : Mem) : List UInt8 :=
  (List.range bytes.length).map fun i => UInt8.ofBitVec (m.read (relativeAddress base i))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop (s.rip - base).toNat)

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov .q _ (.mem a) | .bin .cmp .q _ (.mem a) | .bin .add .q _ (.mem a) =>
      some (a.addr s next, 8)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov .q (.mem a) _ => some (a.addr s next, 8)
    | _ => none)

inductive Fetched (base : Word) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s u : Cpu} {i : Instr} {trace : List TraceEvent}
      (running : s.ms = none) (instruction : fetch base s = some i)
      (remaining : Fetched base (step i s) trace u) :
      Fetched base s (observe s i :: trace) u

def conn (s : Cpu) : Word := s.regs.rdi
def spanPtr (s : Cpu) : Word := s.regs.rsi

structure Entry (base : Word) (s : Cpu) : Prop where
  image : memoryImage base s.mem = bytes
  rip : s.rip = base
  running : s.ms = none
  stack : s.regs.rsp.toNat % 16 = 8
  code : (Quic.Baseline.Region.mk base bytes.length).Valid
  state : AlignedExtent (conn s) connectionSize
  span : AlignedExtent (spanPtr s) 8
  retSlot : AlignedExtent s.regs.rsp 8
  separateCode : Apart (conn s) connectionSize base bytes.length
  separateSpan : Apart (conn s) connectionSize (spanPtr s) 8
  separateRet : Apart (conn s) connectionSize s.regs.rsp 8
  canonicalCode : ∀ i, i < bytes.length → canonical (relativeAddress base i) = true
  canonicalState : ∀ i, i < connectionSize → canonical (relativeAddress (conn s) i) = true
  canonicalSpan : ∀ i, i < 8 → canonical (relativeAddress (spanPtr s) i) = true
  canonicalRet : ∀ i, i < 8 → canonical (relativeAddress s.regs.rsp i) = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false

def before (s : Cpu) : RecoveryState :=
  let read (off : Word) := s.mem.readSize .q (conn s + off)
  ⟨read 0x8f0, read 0x8e0, read 0x8e8, read 0x830, read 0x8d0,
   read 0x8d8, read 0x8c8, read 0x8b8, read 0x8c0⟩

def referenceMemory (s : Cpu) : Mem :=
  if (before s).duration < (s.mem.readSize .q (spanPtr s)).toNat then
    ((s.mem.writeSize .q (conn s + 0x8b8) 2400).writeSize .q (conn s + 0x8c8) 0).writeSize .q
      (conn s + 0x8d8) (before s).latestRTT
  else s.mem

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
  t.regs = { s.regs with rsp := s.regs.rsp + 8, rax := status, rdx := t.regs.rdx } ∧
  (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df) =
    (t.fsBase, t.gsBase, t.xmm, t.mxcsr, t.mmx, t.flags.df)

def ExecutionExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t trace, Fetched base s trace t ∧ t.mem = referenceMemory s ∧ NormalReturn s t ∧
      trace.length ≤ 25

end Quic.PersistentCongestion.X86_64
