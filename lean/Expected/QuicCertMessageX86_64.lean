import X86.Semantics
import Expected.QuicCertMessageBaseline

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x06], ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f, 0x84, 0x9b, 0x00, 0x00, 0x00], ⟨.jcc .e 155, 6⟩),
   ([0x48, 0x3d, 0x00, 0x02, 0x00, 0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 512), 6⟩),
   ([0x0f, 0x87, 0x8f, 0x00, 0x00, 0x00], ⟨.jcc .a 143, 6⟩),
   ([0x48, 0x3b, 0x46, 0x08], ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x0f, 0x87, 0x85, 0x00, 0x00, 0x00], ⟨.jcc .a 133, 6⟩),
   ([0x4c, 0x8b, 0x46, 0x10], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x4c, 0x8b, 0x4e, 0x18], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x4d, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x77, 0x78], ⟨.jcc .a 120, 2⟩),
   ([0x4d, 0x29, 0xc1], ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x4c, 0x8d, 0x50, 0x0d], ⟨.lea .q .r10 {base := some .rax, disp := 13}, 4⟩),
   ([0x4d, 0x39, 0xd1], ⟨.bin .cmp .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x72, 0x66], ⟨.jcc .b 102, 2⟩),
   ([0x4c, 0x01, 0xc2], ⟨.bin .add .q (.reg .rdx) (.reg .r8), 3⟩),
   ([0xc6, 0x02, 0x0b], ⟨.mov .b (.mem {base := some .rdx}) (.imm 11), 3⟩),
   ([0xc6, 0x42, 0x01, 0x00], ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm 0), 4⟩),
   ([0x4c, 0x8d, 0x40, 0x09], ⟨.lea .q .r8 {base := some .rax, disp := 9}, 4⟩),
   ([0x44, 0x88, 0x42, 0x03], ⟨.mov .b (.mem {base := some .rdx, disp := 3}) (.reg .r8), 4⟩),
   ([0x49, 0xc1, 0xe8, 0x08], ⟨.shift .shr .q (.reg .r8) (.imm8 8), 4⟩),
   ([0x44, 0x88, 0x42, 0x02], ⟨.mov .b (.mem {base := some .rdx, disp := 2}) (.reg .r8), 4⟩),
   ([0xc6, 0x42, 0x04, 0x00], ⟨.mov .b (.mem {base := some .rdx, disp := 4}) (.imm 0), 4⟩),
   ([0xc6, 0x42, 0x05, 0x00], ⟨.mov .b (.mem {base := some .rdx, disp := 5}) (.imm 0), 4⟩),
   ([0x4c, 0x8d, 0x40, 0x05], ⟨.lea .q .r8 {base := some .rax, disp := 5}, 4⟩),
   ([0x44, 0x88, 0x42, 0x07], ⟨.mov .b (.mem {base := some .rdx, disp := 7}) (.reg .r8), 4⟩),
   ([0x49, 0xc1, 0xe8, 0x08], ⟨.shift .shr .q (.reg .r8) (.imm8 8), 4⟩),
   ([0x44, 0x88, 0x42, 0x06], ⟨.mov .b (.mem {base := some .rdx, disp := 6}) (.reg .r8), 4⟩),
   ([0xc6, 0x42, 0x08, 0x00], ⟨.mov .b (.mem {base := some .rdx, disp := 8}) (.imm 0), 4⟩),
   ([0x88, 0x42, 0x0a], ⟨.mov .b (.mem {base := some .rdx, disp := 10}) (.reg .rax), 3⟩),
   ([0x49, 0x89, 0xc0], ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x49, 0xc1, 0xe8, 0x08], ⟨.shift .shr .q (.reg .r8) (.imm8 8), 4⟩),
   ([0x44, 0x88, 0x42, 0x09], ⟨.mov .b (.mem {base := some .rdx, disp := 9}) (.reg .r8), 4⟩),
   ([0x48, 0x83, 0xc2, 0x0b], ⟨.bin .add .q (.reg .rdx) (.imm 11), 4⟩),
   ([0x44, 0x8a, 0x07], ⟨.mov .b (.reg .r8) (.mem {base := some .rdi}), 3⟩),
   ([0x44, 0x88, 0x02], ⟨.mov .b (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0x48, 0xff, 0xc2], ⟨.un .inc .q (.reg .rdx), 3⟩),
   ([0x48, 0xff, 0xc8], ⟨.un .dec .q (.reg .rax), 3⟩),
   ([0x75, 0xef], ⟨.jcc .ne (-17), 2⟩),
   ([0xc6, 0x02, 0x00], ⟨.mov .b (.mem {base := some .rdx}) (.imm 0), 3⟩),
   ([0xc6, 0x42, 0x01, 0x00], ⟨.mov .b (.mem {base := some .rdx, disp := 1}) (.imm 0), 4⟩),
   ([0x4c, 0x89, 0x11], ⟨.mov .q (.mem {base := some .rcx}) (.reg .r10), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat :=
  [0, 3, 6, 12, 18, 24, 28, 34, 38, 42, 45, 47, 50, 54, 57, 59, 62, 65, 69, 73, 77, 81, 85, 89, 93, 97, 101, 105, 109, 113, 116, 119, 123, 127, 131, 134, 137, 140, 143, 146, 148, 151, 155, 158, 160, 161, 166, 167, 172]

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
  | .mov .q _ (.mem ea) | .bin .cmp .q _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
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
    s.sourceExtent, s.destinationExtent, (word (atOffset args 16)).toNat, (word args).toNat⟩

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
  sourceExtentEq : s.cpu.mem.readSize .q (atOffset s.cpu.regs.rsi 8) = BitVec.ofNat 64 s.sourceExtent
  destinationExtentEq : s.cpu.mem.readSize .q (atOffset s.cpu.regs.rsi 24) =
    BitVec.ofNat 64 s.destinationExtent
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

end Quic.CertMessage.X86_64
