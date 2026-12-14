import Expected.QuicEqualX86_64
import Reference.QuicBytesIs

namespace Quic.BytesIs.X86_64

open X86
open Quic.Equal (Address address)
abbrev Event := Equal.Registered.Event

def rows : List (Nat × List UInt8 × Instr) :=
  [(0, [0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   (3, [0x48,0x3b,0x01], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rcx}), 3⟩),
   (6, [0x75,0x13], ⟨.jcc .ne 19, 2⟩),
   (8, [0x48,0x89,0xf0], ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩),
   (11, [0x48,0x89,0xd6], ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩),
   (14, [0x48,0x89,0xc2], ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩),
   (17, [0x4c,0x89,0xc1], ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩),
   (20, [0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (22, [0xe9,0x05,0xe3,0xff,0xff], ⟨.jmp (.rel (-7419)), 5⟩),
   (27, [0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (29, [0x49,0x89,0x00], ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩),
   (32, [0xc3], ⟨.ret, 1⟩)]

def image := rows.flatMap fun (_, b, _) => b

def HasImage (base : Address) (m : Mem) : Prop :=
  ∀ i, i < image.length → m.read (address base i) = image[i]!.toBitVec

def fetch (base : Address) (s : Cpu) : Option Instr := do
  let (_, bytes, op) ← rows.find? fun row => row.1 == (s.rip - base).toNat
  let actual := (List.range bytes.length).map fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))
  if actual = bytes then some op else none

def observation (op : Instr) (s : Cpu) : Event :=
  match op.op with
  | .bin .cmp .q (.reg _) (.mem a) => ⟨s.rip, op.len, some (a.addr s (address s.rip op.len), 8), none⟩
  | _ => Equal.X86_64.observation op s

inductive Executes (base : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes base [] s s
  | next {events : List Event} {s t : Cpu} {op : Instr}
      (live : s.ms = none) (fetched : fetch base s = some op)
      (tail : Executes base events (step op s) t) :
      Executes base (observation op s :: events) s t

def count (s : Cpu) := s.mem.readSize .q s.regs.rsi
def extent (s : Cpu) := s.mem.readSize .q s.regs.rcx
def tailPC (base : Address) := base - 7392

structure Entry (base : Address) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  image : HasImage base s.mem
  mismatch : canonical (address base 27) = true
  tail : canonical (tailPC base) = true
  ret : canonical (s.mem.readSize .q s.regs.rsp) = true
  codeApart : ∀ i, i < 8 → ∀ j, j < 33 → address s.regs.r8 i ≠ address base j
  stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.r8 i ≠ address s.regs.rsp j

def event (base : Address) (off width : Nat)
    (read write : Option (Address × Nat) := none) : Event := ⟨address base off, width, read, write⟩

def prefixTrace (base : Address) (s : Cpu) : List Event :=
  [event base 0 3 (some (s.regs.rsi, 8)), event base 3 3 (some (s.regs.rcx, 8)), event base 6 2]

def takeTailTrace (base : Address) : List Event :=
  [event base 8 3, event base 11 3, event base 14 3, event base 17 3, event base 20 2, event base 22 5]

def returnTrace (base : Address) (s : Cpu) : List Event :=
  [event base 27 2, event base 29 3 none (some (s.regs.r8, 8)), event base 32 1 (some (s.regs.rsp, 8))]

def ambient (s : Cpu) : Cpu :=
  Equal.X86_64.ambient {s with regs := {s.regs with rcx := 0}}

def PrefixExpected : Prop :=
  ∀ base s, Entry base s →
    if count s = extent s then
      ∃ t, Executes base (prefixTrace base s ++ takeTailTrace base) s t ∧
        t.rip = tailPC base ∧ t.ms = none ∧ t.mem = s.mem ∧
        t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rdx ∧
        t.regs.rdx = s.regs.rsi ∧ t.regs.rcx = s.regs.r8 ∧ t.regs.rsp = s.regs.rsp ∧
        ambient t = ambient s
    else
      ∃ t, Executes base (prefixTrace base s ++ returnTrace base s) s t ∧
        t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ t.regs.rax = 0 ∧
        t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem.writeSize .q s.regs.r8 0 ∧
        ambient t = ambient s

end Quic.BytesIs.X86_64
