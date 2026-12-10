import X86.Semantics
import Requirements.QuicShellSockaddr

namespace Quic.ShellSockaddr.X86_64

open X86

private def mem (base : GPR) (offset : Int := 0) : Operand :=
  .mem { base := some base, disp := offset }

def bytes : OS → List UInt8
  | .linux =>
      [0x31, 0xc0,
       0x48, 0x89, 0x06,
       0x48, 0x89, 0x46, 0x08,
       0x48, 0x89, 0x46, 0x10,
       0x48, 0x89, 0x46, 0x18,
       0x48, 0x8b, 0x4f, 0x08,
       0x66, 0xc1, 0xc1, 0x08,
       0x66, 0x89, 0x4e, 0x02,
       0x48, 0x83, 0x3f, 0x06,
       0x74, 0x15,
       0x66, 0xc7, 0x06, 0x02, 0x00,
       0x8b, 0x47, 0x10,
       0x89, 0x46, 0x04,
       0x48, 0xc7, 0x02, 0x10, 0x00, 0x00, 0x00,
       0x31, 0xc0,
       0xc3,
       0x66, 0xc7, 0x06, 0x0a, 0x00,
       0x48, 0x8b, 0x47, 0x10,
       0x48, 0x89, 0x46, 0x08,
       0x48, 0x8b, 0x47, 0x18,
       0x48, 0x89, 0x46, 0x10,
       0x48, 0xc7, 0x02, 0x1c, 0x00, 0x00, 0x00,
       0x31, 0xc0,
       0xc3]
  | .macos =>
      [0x31, 0xc0,
       0x48, 0x89, 0x06,
       0x48, 0x89, 0x46, 0x08,
       0x48, 0x89, 0x46, 0x10,
       0x48, 0x89, 0x46, 0x18,
       0x48, 0x8b, 0x4f, 0x08,
       0x66, 0xc1, 0xc1, 0x08,
       0x66, 0x89, 0x4e, 0x02,
       0x48, 0x83, 0x3f, 0x06,
       0x74, 0x17,
       0xc6, 0x06, 0x10,
       0xc6, 0x46, 0x01, 0x02,
       0x8b, 0x47, 0x10,
       0x89, 0x46, 0x04,
       0x48, 0xc7, 0x02, 0x10, 0x00, 0x00, 0x00,
       0x31, 0xc0,
       0xc3,
       0xc6, 0x06, 0x1c,
       0xc6, 0x46, 0x01, 0x1e,
       0x48, 0x8b, 0x47, 0x10,
       0x48, 0x89, 0x46, 0x08,
       0x48, 0x8b, 0x47, 0x18,
       0x48, 0x89, 0x46, 0x10,
       0x48, 0xc7, 0x02, 0x1c, 0x00, 0x00, 0x00,
       0x31, 0xc0,
       0xc3]
  | .windows =>
      [0x31, 0xc0,
       0x48, 0x89, 0x06,
       0x48, 0x89, 0x46, 0x08,
       0x48, 0x89, 0x46, 0x10,
       0x48, 0x89, 0x46, 0x18,
       0x48, 0x8b, 0x4f, 0x08,
       0x66, 0xc1, 0xc1, 0x08,
       0x66, 0x89, 0x4e, 0x02,
       0x48, 0x83, 0x3f, 0x06,
       0x74, 0x15,
       0x66, 0xc7, 0x06, 0x02, 0x00,
       0x8b, 0x47, 0x10,
       0x89, 0x46, 0x04,
       0x48, 0xc7, 0x02, 0x10, 0x00, 0x00, 0x00,
       0x31, 0xc0,
       0xc3,
       0x66, 0xc7, 0x06, 0x17, 0x00,
       0x48, 0x8b, 0x47, 0x10,
       0x48, 0x89, 0x46, 0x08,
       0x48, 0x8b, 0x47, 0x18,
       0x48, 0x89, 0x46, 0x10,
       0x48, 0xc7, 0x02, 0x1c, 0x00, 0x00, 0x00,
       0x31, 0xc0,
       0xc3]

/-- Decode only the instruction encodings used by the pinned leaf images. -/
def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (mem .rsi) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x08 :: _ => some ⟨.mov .q (mem .rsi 8) (.reg .rax), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x10 :: _ => some ⟨.mov .q (mem .rsi 16) (.reg .rax), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x18 :: _ => some ⟨.mov .q (mem .rsi 24) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x4f :: 0x08 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rdi 8), 4⟩
  | 0x66 :: 0xc1 :: 0xc1 :: 0x08 :: _ => some ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩
  | 0x66 :: 0x89 :: 0x4e :: 0x02 :: _ => some ⟨.mov .w (mem .rsi 2) (.reg .rcx), 4⟩
  | 0x48 :: 0x83 :: 0x3f :: 0x06 :: _ => some ⟨.bin .cmp .q (mem .rdi) (.imm 6), 4⟩
  | 0x74 :: 0x15 :: _ => some ⟨.jcc .e 21, 2⟩
  | 0x66 :: 0xc7 :: 0x06 :: 0x02 :: 0x00 :: _ => some ⟨.mov .w (mem .rsi) (.imm 2), 5⟩
  | 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .d (.reg .rax) (mem .rdi 16), 3⟩
  | 0x89 :: 0x46 :: 0x04 :: _ => some ⟨.mov .d (mem .rsi 4) (.reg .rax), 3⟩
  | 0x48 :: 0xc7 :: 0x02 :: 0x10 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .rdx) (.imm 16), 7⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x66 :: 0xc7 :: 0x06 :: 0x0a :: 0x00 :: _ => some ⟨.mov .w (mem .rsi) (.imm 10), 5⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (mem .rdi 16), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (mem .rdi 24), 4⟩
  | 0x48 :: 0xc7 :: 0x02 :: 0x1c :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .rdx) (.imm 28), 7⟩
  | 0x74 :: 0x17 :: _ => some ⟨.jcc .e 23, 2⟩
  | 0xc6 :: 0x06 :: 0x10 :: _ => some ⟨.mov .b (mem .rsi) (.imm 16), 3⟩
  | 0xc6 :: 0x46 :: 0x01 :: 0x02 :: _ => some ⟨.mov .b (mem .rsi 1) (.imm 2), 4⟩
  | 0xc6 :: 0x06 :: 0x1c :: _ => some ⟨.mov .b (mem .rsi) (.imm 28), 3⟩
  | 0xc6 :: 0x46 :: 0x01 :: 0x1e :: _ => some ⟨.mov .b (mem .rsi 1) (.imm 30), 4⟩
  | 0x66 :: 0xc7 :: 0x06 :: 0x17 :: 0x00 :: _ => some ⟨.mov .w (mem .rsi) (.imm 23), 5⟩
  | _ => none

def image (os : OS) (base : Address) (m : Mem) : List UInt8 :=
  (List.range (bytes os).length).map fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))

def fetch (os : OS) (base : Address) (s : Cpu) : Option Instr :=
  decode ((image os base s.mem).drop (s.rip - base).toNat)

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip, (match i.op with
    | .mov size _ (.mem a) | .bin .cmp size (.mem a) _ => some (a.addr s next, size.bytes)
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

def buffers (s : Cpu) : Buffers := ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx⟩

structure Entry (os : OS) (base : Address) (family : Family) (s : Cpu) : Prop where
  extents : EntryBuffers (buffers s) base (bytes os).length
  image : image os base s.mem = bytes os
  pc : s.rip = base
  running : s.ms = none
  family : s.mem.readSize .q (buffers s).input = BitVec.ofNat 64 family.portableCode
  port : s.mem.readSize .q ((buffers s).input + 8) =
    (portAt s.mem.read (buffers s).input).zeroExtend 64
  stack : s.regs.rsp.toNat % 16 = 8
  stackExtent : Span s.regs.rsp 8
  outputStack : Apart (buffers s).output 32 s.regs.rsp 8
  lengthStack : Apart (buffers s).length 8 s.regs.rsp 8
  canonicalCode : ∀ p, Within base (bytes os).length p → canonical p = true
  canonicalInput : ∀ p, Within (buffers s).input 32 p → canonical p = true
  canonicalOutput : ∀ p, Within (buffers s).output 32 p → canonical p = true
  canonicalLength : ∀ p, Within (buffers s).length 8 p → canonical p = true
  canonicalStack : ∀ p, Within s.regs.rsp 8 p → canonical p = true
  returnAddress : canonical (s.mem.readSize .q s.regs.rsp) = true
  direction : s.flags.df = false

def expectedTrace (os : OS) (base : Address) (family : Family) (b : Buffers)
    (rsp : Address) : List TraceEvent :=
  let event (offset : Nat) (r w : Option (Address × Nat)) : TraceEvent := (base + BitVec.ofNat 64 offset, r, w)
  let pure (offset : Nat) := event offset none none
  let read (offset : Nat) (ptr : Address) (n : Nat) := event offset (some (ptr, n)) none
  let write (offset : Nat) (ptr : Address) (n : Nat) := event offset none (some (ptr, n))
  [pure 0, write 2 b.output 8, write 5 (b.output+8) 8, write 9 (b.output+16) 8,
   write 13 (b.output+24) 8, read 17 (b.input+8) 8, pure 21, write 25 (b.output+2) 2,
   read 29 b.input 8, pure 33] ++
  (match os, family with
   | .macos, .ipv4 =>
     [write 35 b.output 1, write 38 (b.output+1) 1, read 42 (b.input+16) 4,
      write 45 (b.output+4) 4, write 48 b.length 8, pure 55, read 57 rsp 8]
   | .macos, .ipv6 =>
     [write 58 b.output 1, write 61 (b.output+1) 1, read 65 (b.input+16) 8,
      write 69 (b.output+8) 8, read 73 (b.input+24) 8, write 77 (b.output+16) 8,
      write 81 b.length 8, pure 88, read 90 rsp 8]
   | _, .ipv4 =>
     [write 35 b.output 2, read 40 (b.input+16) 4,
      write 43 (b.output+4) 4, write 46 b.length 8, pure 53, read 55 rsp 8]
   | _, .ipv6 =>
     [write 56 b.output 2, read 61 (b.input+16) 8, write 65 (b.output+8) 8,
      read 69 (b.input+24) 8, write 73 (b.output+16) 8,
      write 77 b.length 8, pure 84, read 86 rsp 8])

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧
  t.regs = {s.regs with rsp := s.regs.rsp + 8, rax := status, rcx := t.regs.rcx} ∧
  t.ms = none ∧ ambient t = ambient s

def Expected : Prop := ∀ os base family s, Entry os base family s →
  ∃ t, Fetched os base s (expectedTrace os base family (buffers s) s.regs.rsp) t ∧
    ByteResult os family (buffers s) s.mem.read t.mem.read ∧ NormalReturn s t

end Quic.ShellSockaddr.X86_64
