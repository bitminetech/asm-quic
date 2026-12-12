import Expected.QuicHeapAllocLinked
import X86.Semantics

namespace Quic.HeapAlloc.X86_64

open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

def bytes (m : Mem) : Bytes := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read (BitVec.ofNat 64 a)) else 0

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x87 :: 0xb8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 952 }), 7⟩
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x49 :: 0x8d :: 0x40 :: 0xf0 :: _ => some ⟨.lea .q .rax { base := some .r8, disp := -16 }, 4⟩
  | 0x48 :: 0x39 :: 0xc6 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.reg .rax), 3⟩
  | 0x0f :: 0x87 :: 0xc3 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a (195), 6⟩
  | 0x48 :: 0x83 :: 0xc6 :: 0x10 :: _ => some ⟨.bin .add .q (.reg .rsi) (.imm (16)), 4⟩
  | 0xb9 :: 0x06 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rcx) (.imm (6)), 5⟩
  | 0x41 :: 0xba :: 0x40 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r10) (.imm (64)), 6⟩
  | 0x49 :: 0x39 :: 0xf2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩
  | 0x73 :: 0x08 :: _ => some ⟨.jcc .ae (8), 2⟩
  | 0x4d :: 0x01 :: 0xd2 :: _ => some ⟨.bin .add .q (.reg .r10) (.reg .r10), 3⟩
  | 0x48 :: 0xff :: 0xc1 :: _ => some ⟨.un .inc .q (.reg .rcx), 3⟩
  | 0xeb :: 0xf3 :: _ => some ⟨.jmp (.rel (-13)), 2⟩
  | 0x49 :: 0x89 :: 0xc9 :: _ => some ⟨.mov .q (.reg .r9) (.reg .rcx), 3⟩
  | 0x4c :: 0x8b :: 0x9c :: 0xcf :: 0xc8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }), 8⟩
  | 0x49 :: 0x83 :: 0xfb :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩
  | 0x75 :: 0x11 :: _ => some ⟨.jcc .ne (17), 2⟩
  | 0x4d :: 0x39 :: 0xc2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
  | 0x0f :: 0x84 :: 0x8d :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e (141), 6⟩
  | 0xeb :: 0xe1 :: _ => some ⟨.jmp (.rel (-31)), 2⟩
  | 0x4c :: 0x8b :: 0x87 :: 0xb0 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 944 }), 7⟩
  | 0x49 :: 0x01 :: 0xf8 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
  | 0x4b :: 0x8d :: 0x34 :: 0x18 :: _ => some ⟨.lea .q .rsi { base := some .r8, index := some .r11 }, 4⟩
  | 0x48 :: 0x8b :: 0x46 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }), 4⟩
  | 0x48 :: 0x89 :: 0x84 :: 0xcf :: 0xc8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rdi, index := some .rcx, scale := .s8, disp := 968 }) (.reg .rax), 8⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 0x74 :: 0x09 :: _ => some ⟨.jcc .e (9), 2⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x00 :: 0x10 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 16 }) (.imm (-1)), 9⟩
  | 0x4c :: 0x39 :: 0xc9 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩
  | 0x74 :: 0x33 :: _ => some ⟨.jcc .e (51), 2⟩
  | 0x48 :: 0xff :: 0xc9 :: _ => some ⟨.un .dec .q (.reg .rcx), 3⟩
  | 0x49 :: 0xd1 :: 0xea :: _ => some ⟨.shift .shr .q (.reg .r10) (.imm8 1), 3⟩
  | 0x4b :: 0x8d :: 0x04 :: 0x13 :: _ => some ⟨.lea .q .rax { base := some .r11, index := some .r10 }, 4⟩
  | 0x41 :: 0x89 :: 0x0c :: 0x00 :: _ => some ⟨.mov .d (.mem { base := some .r8, index := some .rax }) (.reg .rcx), 4⟩
  | 0x41 :: 0xc7 :: 0x44 :: 0x00 :: 0x04 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.mem { base := some .r8, index := some .rax, disp := 4 }) (.imm (1)), 9⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x00 :: 0x08 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.mem { base := some .r8, index := some .rax, disp := 8 }) (.imm (-1)), 9⟩
  | 0xeb :: 0xc8 :: _ => some ⟨.jmp (.rel (-56)), 2⟩
  | 0x44 :: 0x89 :: 0x0e :: _ => some ⟨.mov .d (.mem { base := some .rsi }) (.reg .r9), 3⟩
  | 0xc7 :: 0x46 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.mem { base := some .rsi, disp := 4 }) (.imm (0)), 7⟩
  | 0x48 :: 0x8b :: 0x87 :: 0xc0 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 960 }), 7⟩
  | 0x4c :: 0x01 :: 0xd0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩
  | 0x48 :: 0x89 :: 0x87 :: 0xc0 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 960 }) (.reg .rax), 7⟩
  | 0x48 :: 0x29 :: 0xfe :: _ => some ⟨.bin .sub .q (.reg .rsi) (.reg .rdi), 3⟩
  | 0xeb :: 0x02 :: _ => some ⟨.jmp (.rel (2)), 2⟩
  | 0x31 :: 0xf6 :: _ => some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
  | 0x48 :: 0x89 :: 0x32 :: _ => some ⟨.mov .q (.mem { base := some .rdx }) (.reg .rsi), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def image : List UInt8 :=
  [0x4c, 0x8b, 0x87, 0xb8, 0x03, 0x00, 0x00, 0x48, 0x8b, 0x36, 0x49, 0x8d, 0x40, 0xf0, 0x48, 0x39, 0xc6, 0x0f, 0x87, 0xc3, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc6, 0x10, 0xb9, 0x06, 0x00, 0x00, 0x00, 0x41, 0xba, 0x40, 0x00, 0x00, 0x00, 0x49, 0x39, 0xf2, 0x73, 0x08, 0x4d, 0x01, 0xd2, 0x48, 0xff, 0xc1, 0xeb, 0xf3, 0x49, 0x89, 0xc9, 0x4c, 0x8b, 0x9c, 0xcf, 0xc8, 0x03, 0x00, 0x00, 0x49, 0x83, 0xfb, 0xff, 0x75, 0x11, 0x4d, 0x39, 0xc2, 0x0f, 0x84, 0x8d, 0x00, 0x00, 0x00, 0x4d, 0x01, 0xd2, 0x48, 0xff, 0xc1, 0xeb, 0xe1, 0x4c, 0x8b, 0x87, 0xb0, 0x03, 0x00, 0x00, 0x49, 0x01, 0xf8, 0x4b, 0x8d, 0x34, 0x18, 0x48, 0x8b, 0x46, 0x08, 0x48, 0x89, 0x84, 0xcf, 0xc8, 0x03, 0x00, 0x00, 0x48, 0x83, 0xf8, 0xff, 0x74, 0x09, 0x49, 0xc7, 0x44, 0x00, 0x10, 0xff, 0xff, 0xff, 0xff, 0x4c, 0x39, 0xc9, 0x74, 0x33, 0x48, 0xff, 0xc9, 0x49, 0xd1, 0xea, 0x4b, 0x8d, 0x04, 0x13, 0x41, 0x89, 0x0c, 0x00, 0x41, 0xc7, 0x44, 0x00, 0x04, 0x01, 0x00, 0x00, 0x00, 0x49, 0xc7, 0x44, 0x00, 0x08, 0xff, 0xff, 0xff, 0xff, 0x49, 0xc7, 0x44, 0x00, 0x10, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0xcf, 0xc8, 0x03, 0x00, 0x00, 0xeb, 0xc8, 0x44, 0x89, 0x0e, 0xc7, 0x46, 0x04, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x87, 0xc0, 0x03, 0x00, 0x00, 0x4c, 0x01, 0xd0, 0x48, 0x89, 0x87, 0xc0, 0x03, 0x00, 0x00, 0x48, 0x29, 0xfe, 0x48, 0x83, 0xc6, 0x10, 0xeb, 0x02, 0x31, 0xf6, 0x48, 0x89, 0x32, 0x31, 0xc0, 0xc3]

def sites : List Nat := [0, 7, 10, 14, 17, 23, 27, 32, 38, 41, 43, 46, 49, 51, 54, 62, 66, 68, 71, 77, 80, 83, 85, 92, 95, 99, 103, 111, 115, 117, 126, 129, 131, 134, 137, 141, 145, 154, 163, 172, 180, 182, 185, 192, 199, 202, 209, 212, 216, 218, 220, 223, 225]

def addr (base : Val) (off : Nat) : Val := base + BitVec.ofNat 64 off

def HasImage (base : Val) (mem : Mem) : Prop :=
  ∀ i, i < image.length → mem.read (addr base i) = image[i]!.toBitVec

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (addr base i)))
    |>.drop ((s.rip - base).toNat))

structure Invocation where
  initial : Cpu
  extent : Nat
  readable : Address → Prop
  writable : Address → Prop

def buffers (base : Val) (a : Invocation) : Buffers :=
  let s := a.initial
  ⟨base, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, s.mem.readSize .q s.regs.rsp,
    a.extent⟩

def width (off : Nat) : Nat :=
  (((sites ++ [image.length]).find? (off < ·)).getD off) - off

def observe (base : Val) (off : Nat) (s : Cpu) : Event :=
  ⟨addr base off, width off, match off with
    | 0 => some (.read, s.regs.rdi + 952, 8)
    | 7 => some (.read, s.regs.rsi, 8)
    | 54 => some (.read, s.regs.rdi + s.regs.rcx * 8 + 968, 8)
    | 85 => some (.read, s.regs.rdi + 944, 8)
    | 99 => some (.read, s.regs.rsi + 8, 8)
    | 103 | 172 => some (.write, s.regs.rdi + s.regs.rcx * 8 + 968, 8)
    | 117 | 163 => some (.write, s.regs.r8 + s.regs.rax + 16, 8)
    | 141 => some (.write, s.regs.r8 + s.regs.rax, 4)
    | 145 => some (.write, s.regs.r8 + s.regs.rax + 4, 4)
    | 154 => some (.write, s.regs.r8 + s.regs.rax + 8, 8)
    | 182 => some (.write, s.regs.rsi, 4)
    | 185 => some (.write, s.regs.rsi + 4, 4)
    | 192 => some (.read, s.regs.rdi + 960, 8)
    | 202 => some (.write, s.regs.rdi + 960, 8)
    | 220 => some (.write, s.regs.rdx, 8)
    | 225 => some (.read, s.regs.rsp, 8)
    | _ => none⟩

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
  heap : Nonempty (Heap (stateBytes (bytes a.initial.mem) (buffers load.actualEntry a))
    (buffers load.actualEntry a).extent)
  readable : ∀ v, (buffers load.actualEntry a).stateRegion.Contains v ∨
    (buffers load.actualEntry a).requestRegion.Contains v ∨
      (Region.mk (buffers load.actualEntry a).stack 8).Contains v →
        a.readable v ∧ canonical v = true
  writable : ∀ v, (buffers load.actualEntry a).stateRegion.Contains v ∨
    (buffers load.actualEntry a).payloadRegion.Contains v →
      a.writable v ∧ canonical v = true
  stackAligned : a.initial.regs.rsp.toNat % 16 = 8
  canonicalCode : ∀ off ∈ sites, canonical (addr load.actualEntry off) = true
  canonicalReturn : canonical (returnPC load) = true

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def preserved (r : GPR) : Prop :=
  r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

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
  statusWord := fun s => s.regs.rax
  returned := fun load a t => t.rip = returnPC load ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
    (∀ r, preserved r → t.regs.get r = a.initial.regs.get r)
  externalActions := fun load events => events.filterMap fun e =>
    if e.pc ∈ sites.map (addr load.actualEntry) then none else some .os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def MacosExpected : Prop := Equal (requirements (registered .macos))
def WindowsExpected : Prop := Equal (requirements (registered .windows))

end Quic.HeapAlloc.X86_64
