import Expected.QuicHeapFreeLinked
import X86.Semantics

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Quic.HeapAlloc Registered
open Quic.Put24.Contract (Load Profile)

def bytes (m : Mem) : Bytes := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read (BitVec.ofNat 64 a)) else 0

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x16 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x0f :: 0x84 :: 0xc1 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e (193), 6⟩
  | 0x4c :: 0x8b :: 0x87 :: 0xb0 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 944 }), 7⟩
  | 0x4c :: 0x29 :: 0xc2 :: _ => some ⟨.bin .sub .q (.reg .rdx) (.reg .r8), 3⟩
  | 0x48 :: 0x83 :: 0xea :: 0x10 :: _ => some ⟨.bin .sub .q (.reg .rdx) (.imm (16)), 4⟩
  | 0x49 :: 0x01 :: 0xf8 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
  | 0x4c :: 0x0f :: 0xbc :: 0x97 :: 0xb8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.bitcnt .bsf .q .r10 (.mem { base := some .rdi, disp := 952 }), 8⟩
  | 0x48 :: 0x8d :: 0xb7 :: 0xc8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.lea .q .rsi { base := some .rdi, disp := 968 }, 7⟩
  | 0x45 :: 0x8b :: 0x0c :: 0x10 :: _ => some ⟨.mov .d (.reg .r9) (.mem { base := some .r8, index := some .rdx }), 4⟩
  | 0x4c :: 0x89 :: 0xc9 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .r9), 3⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm (1)), 5⟩
  | 0x48 :: 0xd3 :: 0xe0 :: _ => some ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | 0x48 :: 0x29 :: 0x87 :: 0xc0 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.bin .sub .q (.mem { base := some .rdi, disp := 960 }) (.reg .rax), 7⟩
  | 0x4d :: 0x39 :: 0xd1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩
  | 0x73 :: 0x59 :: _ => some ⟨.jcc .ae (89), 2⟩
  | 0x48 :: 0x31 :: 0xd0 :: _ => some ⟨.bin .xor .q (.reg .rax) (.reg .rdx), 3⟩
  | 0x4d :: 0x8d :: 0x1c :: 0x00 :: _ => some ⟨.lea .q .r11 { base := some .r8, index := some .rax }, 4⟩
  | 0x41 :: 0x83 :: 0x7b :: 0x04 :: 0x00 :: _ => some ⟨.bin .cmp .d (.mem { base := some .r11, disp := 4 }) (.imm (0)), 5⟩
  | 0x74 :: 0x40 :: _ => some ⟨.jcc .e (64), 2⟩
  | 0x41 :: 0x8b :: 0x0b :: _ => some ⟨.mov .d (.reg .rcx) (.mem { base := some .r11 }), 3⟩
  | 0x4c :: 0x39 :: 0xc9 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
  | 0x75 :: 0x38 :: _ => some ⟨.jcc .ne (56), 2⟩
  | 0x49 :: 0x8b :: 0x4b :: 0x08 :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .r11, disp := 8 }), 4⟩
  | 0x49 :: 0x8b :: 0x7b :: 0x10 :: _ => some ⟨.mov .q (.reg .rdi) (.mem { base := some .r11, disp := 16 }), 4⟩
  | 0x48 :: 0x83 :: 0xff :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .rdi) (.imm (-1)), 4⟩
  | 0x74 :: 0x07 :: _ => some ⟨.jcc .e (7), 2⟩
  | 0x49 :: 0x89 :: 0x4c :: 0x38 :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .r8, index := some .rdi, disp := 8 }) (.reg .rcx), 5⟩
  | 0xeb :: 0x04 :: _ => some ⟨.jmp (.rel (4)), 2⟩
  | 0x4a :: 0x89 :: 0x0c :: 0xce :: _ => some ⟨.mov .q (.mem { base := some .rsi, index := some .r9, scale := .s8 }) (.reg .rcx), 4⟩
  | 0x48 :: 0x83 :: 0xf9 :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩
  | 0x74 :: 0x05 :: _ => some ⟨.jcc .e (5), 2⟩
  | 0x49 :: 0x89 :: 0x7c :: 0x08 :: 0x10 :: _ => some ⟨.mov .q (.mem { base := some .r8, index := some .rcx, disp := 16 }) (.reg .rdi), 5⟩
  | 0x41 :: 0xc7 :: 0x43 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.mem { base := some .r11, disp := 4 }) (.imm (0)), 8⟩
  | 0x48 :: 0x39 :: 0xd0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩
  | 0x48 :: 0x0f :: 0x42 :: 0xd0 :: _ => some ⟨.cmov .b .q .rdx (.reg .rax), 4⟩
  | 0x49 :: 0xff :: 0xc1 :: _ => some ⟨.un .inc .q (.reg .r9), 3⟩
  | 0xeb :: 0xa2 :: _ => some ⟨.jmp (.rel (-94)), 2⟩
  | 0x49 :: 0x8d :: 0x3c :: 0x10 :: _ => some ⟨.lea .q .rdi { base := some .r8, index := some .rdx }, 4⟩
  | 0x44 :: 0x89 :: 0x0f :: _ => some ⟨.mov .d (.mem { base := some .rdi }) (.reg .r9), 3⟩
  | 0xc7 :: 0x47 :: 0x04 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.mem { base := some .rdi, disp := 4 }) (.imm (1)), 7⟩
  | 0x4a :: 0x8b :: 0x0c :: 0xce :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, index := some .r9, scale := .s8 }), 4⟩
  | 0x48 :: 0x89 :: 0x4f :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 8 }) (.reg .rcx), 4⟩
  | 0x48 :: 0xc7 :: 0x47 :: 0x10 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 16 }) (.imm (-1)), 8⟩
  | 0x49 :: 0x89 :: 0x54 :: 0x08 :: 0x10 :: _ => some ⟨.mov .q (.mem { base := some .r8, index := some .rcx, disp := 16 }) (.reg .rdx), 5⟩
  | 0x4a :: 0x89 :: 0x14 :: 0xce :: _ => some ⟨.mov .q (.mem { base := some .rsi, index := some .r9, scale := .s8 }) (.reg .rdx), 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def image : List UInt8 :=
  [0x48, 0x8b, 0x16, 0x48, 0x85, 0xd2, 0x0f, 0x84, 0xc1, 0x00, 0x00, 0x00,
   0x4c, 0x8b, 0x87, 0xb0, 0x03, 0x00, 0x00, 0x4c, 0x29, 0xc2, 0x48, 0x83,
   0xea, 0x10, 0x49, 0x01, 0xf8, 0x4c, 0x0f, 0xbc, 0x97, 0xb8, 0x03, 0x00,
   0x00, 0x48, 0x8d, 0xb7, 0xc8, 0x03, 0x00, 0x00, 0x45, 0x8b, 0x0c, 0x10,
   0x4c, 0x89, 0xc9, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48,
   0x29, 0x87, 0xc0, 0x03, 0x00, 0x00, 0x4d, 0x39, 0xd1, 0x73, 0x59, 0x4c,
   0x89, 0xc9, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x31,
   0xd0, 0x4d, 0x8d, 0x1c, 0x00, 0x41, 0x83, 0x7b, 0x04, 0x00, 0x74, 0x40,
   0x41, 0x8b, 0x0b, 0x4c, 0x39, 0xc9, 0x75, 0x38, 0x49, 0x8b, 0x4b, 0x08,
   0x49, 0x8b, 0x7b, 0x10, 0x48, 0x83, 0xff, 0xff, 0x74, 0x07, 0x49, 0x89,
   0x4c, 0x38, 0x08, 0xeb, 0x04, 0x4a, 0x89, 0x0c, 0xce, 0x48, 0x83, 0xf9,
   0xff, 0x74, 0x05, 0x49, 0x89, 0x7c, 0x08, 0x10, 0x41, 0xc7, 0x43, 0x04,
   0x00, 0x00, 0x00, 0x00, 0x48, 0x39, 0xd0, 0x48, 0x0f, 0x42, 0xd0, 0x49,
   0xff, 0xc1, 0xeb, 0xa2, 0x49, 0x8d, 0x3c, 0x10, 0x44, 0x89, 0x0f, 0xc7,
   0x47, 0x04, 0x01, 0x00, 0x00, 0x00, 0x4a, 0x8b, 0x0c, 0xce, 0x48, 0x89,
   0x4f, 0x08, 0x48, 0xc7, 0x47, 0x10, 0xff, 0xff, 0xff, 0xff, 0x48, 0x83,
   0xf9, 0xff, 0x74, 0x05, 0x49, 0x89, 0x54, 0x08, 0x10, 0x4a, 0x89, 0x14,
   0xce, 0x31, 0xc0, 0xc3]

def sites : List Nat := [0, 3, 6, 12, 19, 22, 26, 29, 37, 44, 48, 51, 56, 59, 66, 69, 71, 74, 79, 82, 85, 89, 94, 96, 99, 102, 104, 108, 112, 116, 118, 123, 125, 129, 133, 135, 140, 148, 151, 155, 158, 160, 164, 167, 174, 178, 182, 190, 194, 196, 201, 205, 207]

def addr (base : Val) (off : Nat) : Val := base + BitVec.ofNat 64 off

def HasImage (base : Val) (mem : Mem) : Prop :=
  ∀ i, i < image.length → mem.read (addr base i) = image[i]!.toBitVec

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (addr base i)))
    |>.drop ((s.rip - base).toNat))

structure Invocation where
  initial : Cpu
  extent : Nat
  heap : Heap (fun a => bytes initial.mem (initial.regs.rdi.toNat + a)) extent
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

def buffers (base : Val) (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨base, s.regs.rdi, s.regs.rsi, s.regs.rsp, s.mem.readSize .q s.regs.rsp,
    a.extent⟩

def width (off : Nat) : Nat :=
  (((sites ++ [image.length]).find? (off < ·)).getD off) - off

def observe (base : Val) (off : Nat) (s : Cpu) : Event :=
  ⟨addr base off, width off, match off with
    | 0 => [(.read, s.regs.rsi, 8)]
    | 12 => [(.read, s.regs.rdi + 944, 8)]
    | 29 => [(.read, s.regs.rdi + 952, 8)]
    | 44 => [(.read, s.regs.r8 + s.regs.rdx, 4)]
    | 59 => [(.read, s.regs.rdi + 960, 8), (.write, s.regs.rdi + 960, 8)]
    | 89 => [(.read, s.regs.r11 + 4, 4)]
    | 96 => [(.read, s.regs.r11, 4)]
    | 104 => [(.read, s.regs.r11 + 8, 8)]
    | 108 => [(.read, s.regs.r11 + 16, 8)]
    | 118 => [(.write, s.regs.r8 + s.regs.rdi + 8, 8)]
    | 125 => [(.write, s.regs.rsi + s.regs.r9 * 8, 8)]
    | 135 => [(.write, s.regs.r8 + s.regs.rcx + 16, 8)]
    | 140 => [(.write, s.regs.r11 + 4, 4)]
    | 164 => [(.write, s.regs.rdi, 4)]
    | 167 => [(.write, s.regs.rdi + 4, 4)]
    | 174 => [(.read, s.regs.rsi + s.regs.r9 * 8, 8)]
    | 178 => [(.write, s.regs.rdi + 8, 8)]
    | 182 => [(.write, s.regs.rdi + 16, 8)]
    | 196 => [(.write, s.regs.r8 + s.regs.rcx + 16, 8)]
    | 201 => [(.write, s.regs.rsi + s.regs.r9 * 8, 8)]
    | 207 => [(.read, s.regs.rsp, 8)]
    | _ => []⟩

inductive Steps (base : Val) : List Event → Cpu → Cpu → Prop where
  | nil (s : Cpu) : Steps base [] s s
  | next {s t : Cpu} {off : Nat} {ins : Instr} {tail : List Event}
      (site : off ∈ sites) (pc : s.rip = addr base off) (live : s.ms = none)
      (fetched : fetch base s = some ins) (rest : Steps base tail (step ins s) t) :
      Steps base (observe base off s :: tail) s t

structure LoadedEntry {profile : Profile} (load : Load profile) (a : Invocation) : Prop where
  pc : a.initial.rip = load.actualEntry
  live : a.initial.ms = none
  image : HasImage load.actualEntry a.initial.mem
  linked : Linked load (buffers load.actualEntry a) a.initial.mem.read
  leases : Leases (buffers load.actualEntry a) X86_64.image.length 8
  offset : validOffset (bytes a.initial.mem) (buffers load.actualEntry a) a.heap
  readable : ∀ v, (buffers load.actualEntry a).stateRegion.Contains v ∨
    (buffers load.actualEntry a).offsetRegion.Contains v ∨
      (Region.mk (buffers load.actualEntry a).stack 8).Contains v →
        a.readable v ∧ canonical v = true
  writable : ∀ v, (buffers load.actualEntry a).stateRegion.Contains v →
      a.writable v ∧ canonical v = true
  directionClear : a.initial.flags.df = false
  stackAligned : a.initial.regs.rsp.toNat % 16 = 8
  codePermission : ∀ i, i < X86_64.image.length → a.executable (addr load.actualEntry i)
  canonicalCode : ∀ off ∈ sites, canonical (addr load.actualEntry off) = true
  canonicalReturn : canonical (returnPC load) = true

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def preserved (r : GPR) : Prop :=
  r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

def ambient (s : Cpu) := (s.flags.df, s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx)

def registered (os : OS) : Model os.profile where
  Initial := Invocation
  Final := Cpu
  image := image
  stackBytes := 8
  entry := LoadedEntry
  run := fun load a events t => Steps load.actualEntry events a.initial t ∧ t.rip = returnPC load
  buffers := fun load s => buffers load.actualEntry s
  before := fun a => bytes a.initial.mem
  after := fun s => bytes s.mem
  heap := fun _ a => a.heap
  statusWord := fun s => s.regs.rax
  returned := fun load a t => t.rip = returnPC load ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
    (∀ r, preserved r → t.regs.get r = a.initial.regs.get r) ∧ ambient t = ambient a.initial
  externalActions := fun load events => events.filterMap fun e =>
    if e.pc ∈ sites.map (addr load.actualEntry) then none else some .os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def MacosExpected : Prop := Equal (requirements (registered .macos))
def WindowsExpected : Prop := Equal (requirements (registered .windows))

end Quic.HeapFree.X86_64
