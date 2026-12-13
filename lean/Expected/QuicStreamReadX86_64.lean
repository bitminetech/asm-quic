import X86.Semantics
import Expected.QuicStreamReadContract

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def encodings : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x41,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 16}), 4⟩),
   ([0x4c,0x8b,0x51,0x08], ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 8}), 4⟩),
   ([0x49,0x29,0xc2], ⟨.bin .sub .q (.reg .r10) (.reg .rax), 3⟩),
   ([0x0f,0x82,0xd3,0x00,0x00,0x00], ⟨.jcc .b 211, 6⟩),
   ([0x4c,0x8b,0x4a,0x08], ⟨.mov .q (.reg .r9) (.mem {base := some .rdx, disp := 8}), 4⟩),
   ([0x4d,0x39,0xca], ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x0f,0x82,0xc6,0x00,0x00,0x00], ⟨.jcc .b 198, 6⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x0f,0x84,0xc3,0x00,0x00,0x00], ⟨.jcc .e 195, 6⟩),
   ([0x49,0x01,0xc0], ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x4c,0x8b,0x12], ⟨.mov .q (.reg .r10) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x8b,0x09], ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}), 3⟩),
   ([0x48,0x8b,0x47,0x60], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 96}), 4⟩),
   ([0x48,0x89,0xc2], ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩),
   ([0x48,0xc1,0xea,0x3e], ⟨.shift .shr .q (.reg .rdx) (.imm8 62), 4⟩),
   ([0x0f,0x85,0x9d,0x00,0x00,0x00], ⟨.jcc .ne 157, 6⟩),
   ([0x4c,0x29,0xd0], ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x0f,0x82,0x94,0x00,0x00,0x00], ⟨.jcc .b 148, 6⟩),
   ([0x4c,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩),
   ([0x0f,0x82,0x8b,0x00,0x00,0x00], ⟨.jcc .b 139, 6⟩),
   ([0x4c,0x2b,0x57,0x58], ⟨.bin .sub .q (.reg .r10) (.mem {base := some .rdi, disp := 88}), 4⟩),
   ([0x0f,0x82,0x81,0x00,0x00,0x00], ⟨.jcc .b 129, 6⟩),
   ([0x4c,0x01,0xd0], ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x48,0x39,0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩),
   ([0x72,0x79], ⟨.jcc .b 121, 2⟩),
   ([0x48,0x83,0xe9,0x10], ⟨.bin .sub .q (.reg .rcx) (.imm 16), 4⟩),
   ([0x72,0x73], ⟨.jcc .b 115, 2⟩),
   ([0x4c,0x8b,0x5f,0x48], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 72}), 4⟩),
   ([0x48,0x89,0xc7], ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩),
   ([0x4d,0x85,0xdb], ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩),
   ([0x74,0x62], ⟨.jcc .e 98, 2⟩),
   ([0x49,0xf7,0xc3,0x07,0x00,0x00,0x00], ⟨.bin .test .q (.reg .r11) (.imm 7), 7⟩),
   ([0x75,0x5e], ⟨.jcc .ne 94, 2⟩),
   ([0x48,0x89,0xc8], ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x4c,0x29,0xd8], ⟨.bin .sub .q (.reg .rax) (.reg .r11), 3⟩),
   ([0x72,0x56], ⟨.jcc .b 86, 2⟩),
   ([0x4a,0x8b,0x54,0x1e,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, index := some .r11, disp := 8}), 5⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x74,0x4c], ⟨.jcc .e 76, 2⟩),
   ([0x48,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x72,0x47], ⟨.jcc .b 71, 2⟩),
   ([0x48,0x29,0xd7], ⟨.bin .sub .q (.reg .rdi) (.reg .rdx), 3⟩),
   ([0x72,0x42], ⟨.jcc .b 66, 2⟩),
   ([0x4a,0x8d,0x44,0x1e,0x10], ⟨.lea .q .rax {base := some .rsi, index := some .r11, disp := 16}, 5⟩),
   ([0x4e,0x8b,0x1c,0x1e], ⟨.mov .q (.reg .r11) (.mem {base := some .rsi, index := some .r11}), 4⟩),
   ([0x49,0x39,0xd2], ⟨.bin .cmp .q (.reg .r10) (.reg .rdx), 3⟩),
   ([0x73,0x2a], ⟨.jcc .ae 42, 2⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x74,0xc3], ⟨.jcc .e (-61), 2⟩),
   ([0x4c,0x01,0xd0], ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c,0x29,0xd2], ⟨.bin .sub .q (.reg .rdx) (.reg .r10), 3⟩),
   ([0x44,0x8a,0x10], ⟨.mov .b (.reg .r10) (.mem {base := some .rax}), 3⟩),
   ([0x45,0x88,0x10], ⟨.mov .b (.mem {base := some .r8}) (.reg .r10), 3⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0x49,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩),
   ([0x49,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩),
   ([0x74,0x06], ⟨.jcc .e 6, 2⟩),
   ([0x48,0x83,0xea,0x01], ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩),
   ([0x75,0xe6], ⟨.jcc .ne (-26), 2⟩),
   ([0x45,0x31,0xd2], ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩),
   ([0xeb,0x9e], ⟨.jmp (.rel (-98)), 2⟩),
   ([0x49,0x29,0xd2], ⟨.bin .sub .q (.reg .r10) (.reg .rdx), 3⟩),
   ([0xeb,0x99], ⟨.jmp (.rel (-103)), 2⟩),
   ([0x48,0x85,0xff], ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩),
   ([0x74,0x0c], ⟨.jcc .e 12, 2⟩),
   ([0xb8,0x02,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat :=
  [0, 4, 8, 11, 17, 21, 24, 30, 33, 39, 42, 45, 48,
   52, 55, 59, 65, 68, 74, 77, 83, 87, 93, 96, 99, 101,
   105, 107, 111, 114, 117, 119, 126, 128, 131, 134, 136, 141, 144,
   146, 149, 151, 154, 156, 161, 165, 168, 170, 173, 175, 178, 181,
   184, 187, 191, 195, 199, 201, 205, 207, 210, 212, 215, 217, 220,
   222, 227, 228, 233, 234, 236]

def decoder (b : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == b)).map Prod.snd

def width (offset : Nat) : Nat :=
  ((encodings[offsets.idxOf offset]?).map (fun row => row.1.length)).getD 0

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decoder ((List.range (width (s.rip - base).toNat)).map
    (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

def observe (i : Instr) (s : Cpu) : Access :=
  let next := address s.rip i.len
  match i.op with
  | .bin _ .q _ (.mem ea)
  | .mov .q _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .b _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .mov .b (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 1)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

structure State where
  cpu : Cpu
  arenaExtent : Nat
  dstExtent : Nat
  publicHeader : Nat → Prop
  payloadLoan : Nat → Prop
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  outside : List (Region × Bool)

inductive Steps (base resume : Val) : State → List Access → State → Prop where
  | returned (s : State) : s.cpu.rip = resume → s.cpu.ms = none → Steps base resume s [] s
  | step {s t : State} {i : Instr} {rest : List Access} :
      s.cpu.rip ≠ resume → s.cpu.ms = none → fetch base s.cpu = some i →
      (∀ j < i.len, s.executable (address s.cpu.rip j)) →
      Steps base resume { s with cpu := X86.step i s.cpu } rest t →
      Steps base resume s (observe i s.cpu :: rest) t

def key {p : Profile} (l : Load p) (s : State) : Public :=
  let r := s.cpu.regs
  keyOf l r.rsp r.rdi r.rsi r.rdx r.rcx r.r8 (s.cpu.mem.readSize .q)

def Image (base : Val) (s : State) : Prop :=
  ∀ j < image.length, s.cpu.mem.read (address base j) = image[j]!.toBitVec ∧
    s.executable (address base j)

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall = linkedCall os.profile
  pc : s.cpu.rip = l.actualEntry
  live : s.cpu.ms = none
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = continuation l
  stackAlign : s.cpu.regs.rsp.toNat % 16 = 8
  geometry : Geometry os.profile (key l s)
  borrowed : Borrowed os.profile (key l s) s.outside
  arenaExtent : (key l s).values.arenaExtent = s.arenaExtent
  dstExtent : (key l s).values.destinationExtent = s.dstExtent
  provenance : Provenance (key l s) (s.cpu.mem.readSize .q) s.publicHeader s.payloadLoan
  image : Image l.actualEntry s
  returnExec : s.executable (continuation l)
  returnCanonical : canonical (continuation l) = true
  canonicalStack : ∀ i ≤ 8, canonical (address s.cpu.regs.rsp i) = true
  canonicalCode : ∀ i < X86_64.image.length, canonical (address l.actualEntry i) = true
  read : ∀ r ∈ dataLoans os.profile (key l s), ∀ a,
    r.Contains a → s.readable a ∧ canonical a = true
  write : ∀ a, (destinationRegion (key l s)).Contains a → s.writable a ∧ canonical a = true

def frame (s t : State) : Prop :=
  let r := t.cpu.regs
  let old := s.cpu.regs
  let saved := { r with
    rax := old.rax, rcx := old.rcx, rdx := old.rdx, rdi := old.rdi, rsi := old.rsi, r8 := old.r8
    r9 := old.r9, r10 := old.r10, r11 := old.r11, rsp := old.rsp }
  {t.cpu with
    regs := saved, rip := s.cpu.rip, flags := s.cpu.flags, mem := s.cpu.mem
    oracle := s.cpu.oracle} = s.cpu ∧
  t.cpu.flags.df = s.cpu.flags.df ∧
  {t with cpu := s.cpu} = s

def machine (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := key
  outside := State.outside
  publicHeader := State.publicHeader
  payloadLoan := State.payloadLoan
  run := fun l => Steps l.actualEntry (continuation l)
  byte := (·.cpu.mem.read)
  word := (·.cpu.mem.readSize .q)
  status := (·.cpu.regs.rax)
  abi := fun l s t => t.cpu.rip = continuation l ∧ t.cpu.ms = none ∧
    t.cpu.regs.rsp = address s.cpu.regs.rsp 8 ∧ frame s t
  frame := frame
  ordinary := fun base e => ∃ i ∈ offsets, e.pc = address base i ∧ e.width = width i

def LinuxExpected : Prop := Baseline.Equal (requirements (machine .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (machine .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (machine .windows))

end Quic.StreamRead.X86_64
