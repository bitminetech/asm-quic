import X86.Semantics
import Expected.QuicActionImages

namespace Quic.Action.X86_64

open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x4f, 0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 16}), 4⟩),
   ([0x4c, 0x8b, 0x07], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩),
   ([0x48, 0x8d, 0x41, 0x18], ⟨.lea .q .rax {base := some .rcx, disp := 24}, 4⟩),
   ([0x49, 0x29, 0xc0], ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x4c, 0x8b, 0x4e, 0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4d, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x72, 0x37], ⟨.jcc .b 55, 2⟩),
   ([0x4c, 0x8b, 0x16], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩),
   ([0x4c, 0x8d, 0x1c, 0x07], ⟨.lea .q .r11 {base := some .rdi, index := some .rax}, 4⟩),
   ([0x4d, 0x89, 0x0b], ⟨.mov .q (.mem {base := some .r11}) (.reg .r9), 3⟩),
   ([0x4d, 0x89, 0x53, 0x08], ⟨.mov .q (.mem {base := some .r11, disp := 8}) (.reg .r10), 4⟩),
   ([0x4e, 0x8d, 0x04, 0x09], ⟨.lea .q .r8 {base := some .rcx, index := some .r9}, 4⟩),
   ([0x49, 0x83, 0xc3, 0x10], ⟨.bin .add .q (.reg .r11) (.imm 16), 4⟩),
   ([0x49, 0x83, 0xe9, 0x10], ⟨.bin .sub .q (.reg .r9) (.imm 16), 4⟩),
   ([0x74, 0x11], ⟨.jcc .e 17, 2⟩),
   ([0x49, 0xc7, 0x03, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .r11}) (.imm 0), 7⟩),
   ([0x49, 0x83, 0xc3, 0x08], ⟨.bin .add .q (.reg .r11) (.imm 8), 4⟩),
   ([0x49, 0x83, 0xe9, 0x08], ⟨.bin .sub .q (.reg .r9) (.imm 8), 4⟩),
   ([0x75, 0xef], ⟨.jcc .ne (-17), 2⟩),
   ([0x4c, 0x89, 0x47, 0x10], ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .r8), 4⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def offsets : List Nat := [0, 4, 7, 11, 14, 18, 21, 23, 26, 30, 33, 37, 41, 45, 49, 51, 58, 62, 66, 68, 72, 75, 77, 78, 83]

def decode (bytes : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == bytes)).map Prod.snd

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let width := ((encodings[offsets.idxOf (s.rip - base).toNat]?).map
    (fun row => row.1.length)).getD 0
  decode ((List.range width).map fun i => UInt8.ofBitVec (s.mem.read (address s.rip i)))

def observe (i : Instr) (s : Cpu) : InstructionEvent :=
  let next := address s.rip i.len
  match i.op with
  | .mov .q _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

structure Input where
  cpu : Cpu
  extent : Nat
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

def key {os : OS} (l : Load os.profile) (s : Input) : Public :=
  let r := s.cpu.regs
  ⟨l.actualEntry, r.rdi, s.extent, r.rsi, r.rdx, r.rsp, continuation l,
    (s.cpu.mem.readSize .q (address r.rdi 16)).toNat,
    (s.cpu.mem.readSize .q (address r.rsi 8)).toNat⟩

structure Entry (os : OS) (l : Load os.profile) (s : Input) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  active : s.cpu.ms = none
  pc : s.cpu.rip = l.actualEntry
  geometry : Geometry os.profile imageX86 (key (os := os) l s)
  image : ∀ i < imageX86.length, let a := address l.actualEntry i
    s.cpu.mem.read a = imageX86[i]!.toBitVec ∧ s.executable a ∧ canonical a = true
  returnRead : s.cpu.mem.readSize .q s.cpu.regs.rsp = continuation l
  returnCanonical : canonical (continuation l) = true
  stackCanonical : canonical (address s.cpu.regs.rsp 8) = true
  stackAligned : s.cpu.regs.rsp.toNat % 16 = 8
  offset : s.cpu.mem.readSize .q (address s.cpu.regs.rdi 8) = 24
  size : (s.cpu.mem.readSize .q s.cpu.regs.rdi).toNat = s.extent
  readsAllowed : ∀ r ∈ [(key (os := os) l s).list, (key (os := os) l s).input,
      (key (os := os) l s).stackRegion os.profile],
    ∀ a, r.Contains a → s.readable a ∧ canonical a = true
  writesAllowed : ∀ r ∈ [(key (os := os) l s).list, (key (os := os) l s).result],
    ∀ a, r.Contains a → s.writable a ∧ canonical a = true

inductive Executes (base target : Address) (x : Input) :
    List InstructionEvent → Cpu → Cpu → Prop where
  | returned {s : Cpu} (pc : s.rip = target) (alive : s.ms = none) :
      Executes base target x [] s s
  | next {trace : List InstructionEvent} {s t : Cpu} {i : Instr}
      (inside : s.rip ≠ target) (alive : s.ms = none)
      (loaded : fetch base s = some i)
      (instructionLease : ∀ j < i.len, x.executable (address s.rip j))
      (dataLease : (∀ a w, (observe i s).read = some (a, w) →
        ∀ j < w, x.readable (address a j)) ∧
        (∀ a w, (observe i s).write = some (a, w) →
          ∀ j < w, x.writable (address a j)))
      (tail : Executes base target x trace (X86.step i s) t) :
      Executes base target x (observe i s :: trace) s t

def preserved (s t : Cpu) : Prop :=
  let r := t.regs
  let r' := s.regs
  let regs := { r with
    rax := r'.rax, rcx := r'.rcx, r8 := r'.r8, r9 := r'.r9, r10 := r'.r10,
    r11 := r'.r11, rsp := r'.rsp }
  { t with regs := regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s ∧
    t.flags.df = s.flags.df

def registered (os : OS) : Model os.profile where
  Initial := Input
  Final := Cpu
  image := imageX86
  initial := Entry os
  key := key (os := os)
  kind := fun s => s.cpu.mem.readSize .q s.cpu.regs.rsi
  execute := fun l s trace effects t =>
    Executes l.actualEntry (continuation l) s trace s.cpu t ∧ effects = []
  before := fun s => s.cpu.mem.read
  after := fun t => t.mem.read
  status := fun t => t.regs.rax
  abi := fun l s t => t.rip = continuation l ∧ t.ms = none ∧
    t.regs.rsp = address s.cpu.regs.rsp 8 ∧ preserved s.cpu t

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.Action.X86_64
