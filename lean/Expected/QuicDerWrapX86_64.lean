import X86.Semantics
import Expected.QuicDerWrapBaseline

namespace Quic.DerWrap.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def encodings : List (List UInt8 × Instr) :=
  [([0x48,0x03,0x7e,0x10], ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x03,0x56,0x18], ⟨.bin .add .q (.reg .rdx) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x4c,0x8b,0x46,0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x44,0x8a,0x0e], ⟨.mov .b (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x44,0x88,0x0a], ⟨.mov .b (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   ([0x49,0x89,0xd2], ⟨.mov .q (.reg .r10) (.reg .rdx), 3⟩),
   ([0x48,0xff,0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x49,0x81,0xf8,0x80,0x00,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩),
   ([0x72,0x23], ⟨.jcc .b 35, 2⟩),
   ([0x49,0x81,0xf8,0x00,0x01,0x00,0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 256), 7⟩),
   ([0x72,0x14], ⟨.jcc .b 20, 2⟩),
   ([0xc6,0x02,0x82], ⟨.mov .b (.mem {base := some .rdx}) (.imm 130), 3⟩),
   ([0x4d,0x89,0xc1], ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x49,0xc1,0xe9,0x08], ⟨.shift .shr .q (.reg .r9) (.imm8 8), 4⟩),
   ([0x44,0x88,0x4a,0x01], ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.reg .r9), 4⟩),
   ([0x48,0x83,0xc2,0x02], ⟨.bin .add .q (.reg .rdx) (.imm 2), 4⟩),
   ([0xeb,0x06], ⟨.jmp (.rel 6), 2⟩),
   ([0xc6,0x02,0x81], ⟨.mov .b (.mem {base := some .rdx}) (.imm 129), 3⟩),
   ([0x48,0xff,0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x44,0x88,0x02], ⟨.mov .b (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x48,0xff,0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x48,0x89,0xd0], ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x4c,0x29,0xd0], ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩),
   ([0x4c,0x01,0xc0], ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x48,0x89,0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩),
   ([0x4d,0x85,0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   ([0x74,0x11], ⟨.jcc .e 17, 2⟩),
   ([0x44,0x8a,0x0f], ⟨.mov .b (.reg .r9) (.mem {base := some .rdi}), 3⟩),
   ([0x44,0x88,0x0a], ⟨.mov .b (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   ([0x48,0xff,0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0x48,0xff,0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x49,0xff,0xc8], ⟨.un .dec .q (.reg .r8), 3⟩),
   ([0x75,0xef], ⟨.jcc .ne (-17), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 4, 8, 12, 15, 18, 21, 24, 31, 33, 40, 42, 45, 48, 52, 56, 60, 62, 65, 68, 71, 74, 77, 80, 83, 86, 89, 91, 94, 97, 100, 103, 106, 108, 110]

def decoder (b : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == b)).map Prod.snd

def width (offset : Nat) : Nat :=
  ((encodings[offsets.idxOf offset]?).map (fun row => row.1.length)).getD 0

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decoder ((List.range (width (s.rip - base).toNat)).map
    (fun i => UInt8.ofBitVec (s.mem.read (atOffset s.rip i))))

def observe (i : Instr) (s : Cpu) : Access :=
  let next := atOffset s.rip i.len
  match i.op with
  | .mov .q _ (.mem ea) | .bin .add .q _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .b _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .mov .b (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 1)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

structure State where
  cpu : Cpu
  sourceExtent : Nat
  destinationExtent : Nat
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  outside : List (Region × Bool)

inductive Steps (base resume : Val) : State → List Access → State → Prop where
  | returned (s : State) : s.cpu.rip = resume → s.cpu.ms = none → Steps base resume s [] s
  | step {s t : State} {i : Instr} {rest : List Access} :
      s.cpu.rip ≠ resume → s.cpu.ms = none → fetch base s.cpu = some i →
      (∀ j < i.len, s.executable (atOffset s.cpu.rip j)) →
      Steps base resume { s with cpu := X86.step i s.cpu } rest t →
      Steps base resume s (observe i s.cpu :: rest) t

def key {p : Profile} (l : Load p) (s : State) : Public :=
  let r := s.cpu.regs
  let args := r.rsi
  let word := s.cpu.mem.readSize .q
  ⟨l.actualEntry, continuation l, r.rdi, args, r.rdx, r.rcx, r.rsp,
    s.sourceExtent, s.destinationExtent, (word (atOffset args 16)).toNat,
    (word (atOffset args 24)).toNat, (word (atOffset args 8)).toNat⟩

def Image (base : Val) (s : State) : Prop :=
  ∀ j < image.length, s.cpu.mem.read (atOffset base j) = image[j]!.toBitVec ∧
    s.executable (atOffset base j)

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall ∈ linkedCalls os.profile
  pc : s.cpu.rip = l.actualEntry
  live : s.cpu.ms = none
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = continuation l
  stackAlign : s.cpu.regs.rsp.toNat % 16 = 8
  geometry : Geometry os.profile image.length (key l s)
  borrowed : Borrowed os.profile image.length (key l s) s.outside
  image : Image l.actualEntry s
  returnExec : s.executable (continuation l)
  returnCanonical : canonical (continuation l) = true
  canonicalStack : ∀ i ≤ 8, canonical (atOffset s.cpu.regs.rsp i) = true
  canonicalCode : ∀ i < X86_64.image.length, canonical (atOffset l.actualEntry i) = true
  tagValid : PermittedTag (UInt8.ofBitVec (s.cpu.mem.read s.cpu.regs.rsi))
  read : ∀ r ∈ [srcRegion (key l s), argsRegion (key l s), stackRegion os.profile (key l s)],
    ∀ a, r.Contains a → s.readable a ∧ canonical a = true
  write : ∀ r ∈ [dstRegion (key l s), writtenRegion (key l s)],
    ∀ a, r.Contains a → s.writable a ∧ canonical a = true


def frame (s t : State) : Prop :=
  let r := t.cpu.regs
  let old := s.cpu.regs
  let saved := { r with
    rax := old.rax, rdi := old.rdi, rdx := old.rdx, r8 := old.r8
    r9 := old.r9, r10 := old.r10, rsp := old.rsp }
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
  run := fun l => Steps l.actualEntry (continuation l)
  byte := (·.cpu.mem.read)
  word := (·.cpu.mem.readSize .q)
  status := (·.cpu.regs.rax)
  abi := fun l s t => t.cpu.rip = continuation l ∧ t.cpu.ms = none ∧
    t.cpu.regs.rsp = atOffset s.cpu.regs.rsp 8 ∧ frame s t
  frame := frame
  ordinary := fun base e => ∃ i ∈ offsets, e.pc = atOffset base i ∧ e.width = width i

def LinuxExpected : Prop := Baseline.Equal (requirements (machine .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (machine .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (machine .windows))

end Quic.DerWrap.X86_64
