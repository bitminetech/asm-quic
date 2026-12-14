import Expected.QuicEqualX86_64
import Reference.QuicCidIs

namespace Quic.CidIs.X86_64

open X86
open Quic.Equal (Address address)
abbrev Event := Equal.Registered.Event

def rows : List (Nat × List UInt8 × Instr) :=
  [(0, [0x48,0x8b,0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   (3, [0x48,0x3b,0x02], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   (6, [0x75,0x15], ⟨.jcc .ne 21, 2⟩),
   (8, [0x48,0x83,0xf8,0x14], ⟨.bin .cmp .q (.reg .rax) (.imm 20), 4⟩),
   (12, [0x77,0x0f], ⟨.jcc .a 15, 2⟩),
   (14, [0x48,0x89,0xf0], ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩),
   (17, [0x48,0x8d,0x72,0x08], ⟨.lea .q .rsi {base := some .rdx, disp := 8}, 4⟩),
   (21, [0x48,0x89,0xc2], ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩),
   (24, [0xe9,0xe3,0xa1,0xff,0xff], ⟨.jmp (.rel (-24093)), 5⟩),
   (29, [0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (31, [0x48,0x89,0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩),
   (34, [0xc3], ⟨.ret, 1⟩)]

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
def extent (s : Cpu) := s.mem.readSize .q s.regs.rdx
def payload (s : Cpu) := address s.regs.rdx payloadOffset
def compares (s : Cpu) : Prop := count s = extent s ∧ (count s).toNat ≤ CidPut.wireLimit
instance (s : Cpu) : Decidable (compares s) := inferInstanceAs (Decidable (_ ∧ _))
def tailPC (base : Address) := base - 24064

structure Entry (base : Address) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  image : HasImage base s.mem
  mismatch : canonical (address base 29) = true
  tail : canonical (tailPC base) = true
  ret : canonical (s.mem.readSize .q s.regs.rsp) = true
  codeApart : ∀ i, i < 8 → ∀ j, j < 35 → address s.regs.rcx i ≠ address base j
  stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rcx i ≠ address s.regs.rsp j

def event (base : Address) (off width : Nat)
    (read write : Option (Address × Nat) := none) : Event := ⟨address base off, width, read, write⟩

def prefixTrace (base : Address) (s : Cpu) : List Event :=
  [event base 0 3 (some (s.regs.rsi, 8)), event base 3 3 (some (s.regs.rdx, 8)), event base 6 2]

def boundTrace (base : Address) (s : Cpu) : List Event :=
  if count s = extent s then [event base 8 4, event base 12 2] else []

def takeTailTrace (base : Address) : List Event :=
  [event base 14 3, event base 17 4, event base 21 3, event base 24 5]

def returnTrace (base : Address) (s : Cpu) : List Event :=
  [event base 29 2, event base 31 3 none (some (s.regs.rcx, 8)), event base 34 1 (some (s.regs.rsp, 8))]

def ambient (s : Cpu) : Cpu :=
  Equal.X86_64.ambient {s with regs := {s.regs with rcx := 0}}

def PrefixExpected : Prop :=
  ∀ base s, Entry base s →
    if compares s then
      ∃ t, Executes base ((prefixTrace base s ++ boundTrace base s) ++ takeTailTrace base) s t ∧
        t.rip = tailPC base ∧ t.ms = none ∧ t.mem = s.mem ∧
        t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = payload s ∧
        t.regs.rdx = s.regs.rsi ∧ t.regs.rcx = s.regs.rcx ∧ t.regs.rsp = s.regs.rsp ∧
        ambient t = ambient s
    else
      ∃ t, Executes base ((prefixTrace base s ++ boundTrace base s) ++ returnTrace base s) s t ∧
        t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ t.regs.rax = 0 ∧
        t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem.writeSize .q s.regs.rcx 0 ∧
        ambient t = ambient s

end Quic.CidIs.X86_64
