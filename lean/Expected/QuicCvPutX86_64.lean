import X86.Semantics
import Expected.QuicCvPutBaseline

namespace Quic.CvPut.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def encodings : List (List UInt8 × Instr) := [
    ([0x48, 0x81, 0x3a, 0x9a, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem {base := some .rdx}) (.imm 154), 7⟩),
    ([0x0f, 0x82, 0x9f, 0x00, 0x00, 0x00], ⟨.jcc .b 159, 6⟩),
    ([0x48, 0xc7, 0x42, 0x08, 0x18, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.imm 24), 8⟩),
    ([0x48, 0xc7, 0x42, 0x10, 0x82, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdx, disp := 16}) (.imm 130), 8⟩),
    ([0x49, 0xb8, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20], ⟨.mov .q (.reg .r8) (.imm 0x2020202020202020), 10⟩),
    ([0x4c, 0x89, 0x42, 0x18], ⟨.mov .q (.mem {base := some .rdx, disp := 24}) (.reg .r8), 4⟩),
    ([0x4c, 0x89, 0x42, 0x20], ⟨.mov .q (.mem {base := some .rdx, disp := 32}) (.reg .r8), 4⟩),
    ([0x4c, 0x89, 0x42, 0x28], ⟨.mov .q (.mem {base := some .rdx, disp := 40}) (.reg .r8), 4⟩),
    ([0x4c, 0x89, 0x42, 0x30], ⟨.mov .q (.mem {base := some .rdx, disp := 48}) (.reg .r8), 4⟩),
    ([0x4c, 0x89, 0x42, 0x38], ⟨.mov .q (.mem {base := some .rdx, disp := 56}) (.reg .r8), 4⟩),
    ([0x4c, 0x89, 0x42, 0x40], ⟨.mov .q (.mem {base := some .rdx, disp := 64}) (.reg .r8), 4⟩),
    ([0x4c, 0x89, 0x42, 0x48], ⟨.mov .q (.mem {base := some .rdx, disp := 72}) (.reg .r8), 4⟩),
    ([0x4c, 0x89, 0x42, 0x50], ⟨.mov .q (.mem {base := some .rdx, disp := 80}) (.reg .r8), 4⟩),
    ([0x49, 0xb8, 0x54, 0x4c, 0x53, 0x20, 0x31, 0x2e, 0x33, 0x2c], ⟨.mov .q (.reg .r8) (.imm 0x2c332e3120534c54), 10⟩),
    ([0x4c, 0x89, 0x42, 0x58], ⟨.mov .q (.mem {base := some .rdx, disp := 88}) (.reg .r8), 4⟩),
    ([0x48, 0x83, 0x3f, 0x00], ⟨.bin .cmp .q (.mem {base := some .rdi}) (.imm 0), 4⟩),
    ([0x74, 0x0c], ⟨.jcc .e 12, 2⟩),
    ([0x49, 0xb8, 0x20, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72, 0x20], ⟨.mov .q (.reg .r8) (.imm 0x2072657672657320), 10⟩),
    ([0xeb, 0x0a], ⟨.jmp (.rel 10), 2⟩),
    ([0x49, 0xb8, 0x20, 0x63, 0x6c, 0x69, 0x65, 0x6e, 0x74, 0x20], ⟨.mov .q (.reg .r8) (.imm 0x20746e65696c6320), 10⟩),
    ([0x4c, 0x89, 0x42, 0x60], ⟨.mov .q (.mem {base := some .rdx, disp := 96}) (.reg .r8), 4⟩),
    ([0x49, 0xb8, 0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63], ⟨.mov .q (.reg .r8) (.imm 0x6369666974726543), 10⟩),
    ([0x4c, 0x89, 0x42, 0x68], ⟨.mov .q (.mem {base := some .rdx, disp := 104}) (.reg .r8), 4⟩),
    ([0x49, 0xb8, 0x61, 0x74, 0x65, 0x56, 0x65, 0x72, 0x69, 0x66], ⟨.mov .q (.reg .r8) (.imm 0x6669726556657461), 10⟩),
    ([0x4c, 0x89, 0x42, 0x70], ⟨.mov .q (.mem {base := some .rdx, disp := 112}) (.reg .r8), 4⟩),
    ([0x66, 0xc7, 0x42, 0x78, 0x79, 0x00], ⟨.mov .w (.mem {base := some .rdx, disp := 120}) (.imm 121), 6⟩),
    ([0x31, 0xc9], ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩),
    ([0x44, 0x8a, 0x04, 0x0e], ⟨.mov .b (.reg .r8) (.mem {base := some .rsi, index := some .rcx}), 4⟩),
    ([0x44, 0x88, 0x44, 0x0a, 0x7a], ⟨.mov .b (.mem {base := some .rdx, index := some .rcx, disp := 122}) (.reg .r8), 5⟩),
    ([0xff, 0xc1], ⟨.un .inc .d (.reg .rcx), 2⟩),
    ([0x83, 0xf9, 0x20], ⟨.bin .cmp .d (.reg .rcx) (.imm 32), 3⟩),
    ([0x75, 0xf0], ⟨.jcc .ne (-16), 2⟩),
    ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
    ([0xc3], ⟨.ret, 1⟩),
    ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
    ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 7, 13, 21, 29, 39, 43, 47, 51, 55, 59, 63, 67, 71, 81, 85, 89, 91, 101, 103, 113, 117, 127, 131, 141, 145, 151, 153, 157, 162, 164, 167, 169, 171, 172, 177]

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
  | .mov .q _ (.mem ea) | .bin .cmp .q (.mem ea) _ => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .b _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .mov .b (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 1)⟩
  | .mov .w (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 2)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

structure State where
  cpu : Cpu
  extent : Nat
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
  ⟨l.actualEntry, continuation l, r.rdi, r.rsi, r.rdx, r.rsp, s.extent,
    (s.cpu.mem.readSize .q r.rdx).toNat, s.cpu.mem.readSize .q r.rdi != 0⟩

def Image (base : Val) (s : State) : Prop :=
  ∀ j < image.length, s.cpu.mem.read (atOffset base j) = image[j]!.toBitVec ∧
    s.executable (atOffset base j)

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall ∈ linkedCalls os.profile
  linked : Linked l (key l s) s.cpu.mem.read s.executable
  direction : s.cpu.flags.df = false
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
  read : ∀ r ∈ [headerRegion (key l s), hashRegion (key l s), roleRegion (key l s),
      stackRegion os.profile (key l s)], ∀ a, r.Contains a → s.readable a ∧ canonical a = true
  write : ∀ a, (outputRegion (key l s)).Contains a → s.writable a ∧ canonical a = true

def frame (s t : State) : Prop :=
  let r := t.cpu.regs
  let old := s.cpu.regs
  let saved := { r with
    rax := old.rax, rcx := old.rcx, rsi := old.rsi, r8 := old.r8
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

end Quic.CvPut.X86_64
