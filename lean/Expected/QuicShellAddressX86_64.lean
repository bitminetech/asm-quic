import X86.Semantics
import Reference.QuicShellAddress

namespace Quic.ShellAddress.X86_64

open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult

open X86

private def mem (base : GPR) (offset : Int := 0) : Operand :=
  .mem { base := some base, disp := offset }

def bytes : OS → List UInt8
  | .linux =>
      [0x31, 0xc0, 0x48, 0x89, 0x06, 0x48, 0x89, 0x46, 0x08, 0x48, 0x89, 0x46,
       0x10, 0x48, 0x89, 0x46, 0x18, 0x0f, 0xb7, 0x57, 0x02, 0x66, 0xc1, 0xc2,
       0x08, 0x48, 0x89, 0x56, 0x08, 0x66, 0x83, 0x3f, 0x0a, 0x74, 0x0e, 0x48,
       0xc7, 0x06, 0x04, 0x00, 0x00, 0x00, 0x8b, 0x4f, 0x04, 0x89, 0x4e, 0x10,
       0xc3, 0x48, 0xc7, 0x06, 0x06, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4f, 0x08,
       0x48, 0x89, 0x4e, 0x10, 0x48, 0x8b, 0x4f, 0x10, 0x48, 0x89, 0x4e, 0x18,
       0xc3]
  | .macos =>
      [0x31, 0xc0, 0x48, 0x89, 0x06, 0x48, 0x89, 0x46, 0x08, 0x48, 0x89, 0x46,
       0x10, 0x48, 0x89, 0x46, 0x18, 0x0f, 0xb7, 0x57, 0x02, 0x66, 0xc1, 0xc2,
       0x08, 0x48, 0x89, 0x56, 0x08, 0x80, 0x7f, 0x01, 0x1e, 0x74, 0x0e, 0x48,
       0xc7, 0x06, 0x04, 0x00, 0x00, 0x00, 0x8b, 0x4f, 0x04, 0x89, 0x4e, 0x10,
       0xc3, 0x48, 0xc7, 0x06, 0x06, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4f, 0x08,
       0x48, 0x89, 0x4e, 0x10, 0x48, 0x8b, 0x4f, 0x10, 0x48, 0x89, 0x4e, 0x18,
       0xc3]
  | .windows =>
      [0x31, 0xc0, 0x48, 0x89, 0x06, 0x48, 0x89, 0x46, 0x08, 0x48, 0x89, 0x46,
       0x10, 0x48, 0x89, 0x46, 0x18, 0x0f, 0xb7, 0x57, 0x02, 0x66, 0xc1, 0xc2,
       0x08, 0x48, 0x89, 0x56, 0x08, 0x66, 0x83, 0x3f, 0x17, 0x74, 0x0e, 0x48,
       0xc7, 0x06, 0x04, 0x00, 0x00, 0x00, 0x8b, 0x4f, 0x04, 0x89, 0x4e, 0x10,
       0xc3, 0x48, 0xc7, 0x06, 0x06, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x4f, 0x08,
       0x48, 0x89, 0x4e, 0x10, 0x48, 0x8b, 0x4f, 0x10, 0x48, 0x89, 0x4e, 0x18,
       0xc3]

def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (mem .rsi 0) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x08 :: _ => some ⟨.mov .q (mem .rsi 8) (.reg .rax), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x10 :: _ => some ⟨.mov .q (mem .rsi 16) (.reg .rax), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x18 :: _ => some ⟨.mov .q (mem .rsi 24) (.reg .rax), 4⟩
  | 0x0f :: 0xb7 :: 0x57 :: 0x02 :: _ => some ⟨.movx .zero .d .w .rdx (mem .rdi 2), 4⟩
  | 0x66 :: 0xc1 :: 0xc2 :: 0x08 :: _ => some ⟨.rot .rol .w (.reg .rdx) (.imm8 8), 4⟩
  | 0x48 :: 0x89 :: 0x56 :: 0x08 :: _ => some ⟨.mov .q (mem .rsi 8) (.reg .rdx), 4⟩
  | 0x66 :: 0x83 :: 0x3f :: 0x0a :: _ => some ⟨.bin .cmp .w (mem .rdi) (.imm 10), 4⟩
  | 0x74 :: 0x0e :: _ => some ⟨.jcc .e 14, 2⟩
  | 0x48 :: 0xc7 :: 0x06 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .rsi) (.imm 4), 7⟩
  | 0x8b :: 0x4f :: 0x04 :: _ => some ⟨.mov .d (.reg .rcx) (mem .rdi 4), 3⟩
  | 0x89 :: 0x4e :: 0x10 :: _ => some ⟨.mov .d (mem .rsi 16) (.reg .rcx), 3⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0xc7 :: 0x06 :: 0x06 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (mem .rsi) (.imm 6), 7⟩
  | 0x48 :: 0x8b :: 0x4f :: 0x08 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rdi 8), 4⟩
  | 0x48 :: 0x89 :: 0x4e :: 0x10 :: _ => some ⟨.mov .q (mem .rsi 16) (.reg .rcx), 4⟩
  | 0x48 :: 0x8b :: 0x4f :: 0x10 :: _ => some ⟨.mov .q (.reg .rcx) (mem .rdi 16), 4⟩
  | 0x48 :: 0x89 :: 0x4e :: 0x18 :: _ => some ⟨.mov .q (mem .rsi 24) (.reg .rcx), 4⟩
  | 0x80 :: 0x7f :: 0x01 :: 0x1e :: _ => some ⟨.bin .cmp .b (mem .rdi 1) (.imm 30), 4⟩
  | 0x66 :: 0x83 :: 0x3f :: 0x17 :: _ => some ⟨.bin .cmp .w (mem .rdi) (.imm 23), 4⟩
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

def buffers (s : Cpu) : Buffers := ⟨s.regs.rdi, s.regs.rsi⟩

structure Entry (os : OS) (base : Address) (family : Family) (s : Cpu) : Prop where
  extents : EntryBuffers family (buffers s) base (bytes os).length
  image : image os base s.mem = bytes os
  pc : s.rip = base
  running : s.ms = none
  familyBytes : s.mem.readSize (if os = .macos then .b else .w)
    ((buffers s).input + BitVec.ofNat 64 (familyOffset os)) = BitVec.ofNat 64 (nativeFamily os family)
  stack : s.regs.rsp.toNat % 16 = 8
  stackExtent : Span s.regs.rsp 8
  outputStack : Apart (buffers s).output 32 s.regs.rsp 8
  canonicalCode : ∀ p, Within base (bytes os).length p → canonical p = true
  canonicalInput : ∀ p, Within (buffers s).input (nativeLength family) p → canonical p = true
  canonicalOutput : ∀ p, Within (buffers s).output 32 p → canonical p = true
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
   write 13 (b.output+24) 8, read 17 (b.input+2) 2, pure 21, write 25 (b.output+8) 8,
   read 29 (b.input + BitVec.ofNat 64 (familyOffset os)) (familyWidth os), pure 33] ++
  match family with
  | .ipv4 => [write 35 b.output 8, read 42 (b.input+4) 4, write 45 (b.output+16) 4, read 48 rsp 8]
  | .ipv6 => [write 49 b.output 8, read 56 (b.input+8) 8, write 60 (b.output+16) 8,
              read 64 (b.input+16) 8, write 68 (b.output+24) 8, read 72 rsp 8]

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def NormalReturn (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧
  t.regs = {s.regs with rsp := s.regs.rsp + 8, rax := status, rcx := t.regs.rcx, rdx := t.regs.rdx} ∧
  t.ms = none ∧ ambient t = ambient s

def Expected : Prop := ∀ os base family s, Entry os base family s →
  ∃ t, Fetched os base s (expectedTrace os base family (buffers s) s.regs.rsp) t ∧
    ByteResult family (buffers s) s.mem.read t.mem.read ∧ NormalReturn s t

end Quic.ShellAddress.X86_64
