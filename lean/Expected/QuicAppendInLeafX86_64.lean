import X86.Semantics
import Expected.QuicAppendInLeafBaseline

namespace Quic.AppendIn.Leaf.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def encodings : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   ([0x48,0x8b,0x0a], ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx}), 3⟩),
   ([0x41,0xb8,0x10,0x1d,0,0], ⟨.mov .d (.reg .r8) (.imm 7440), 6⟩),
   ([0x49,0x29,0xc0], ⟨.bin .sub .q (.reg .r8) (.reg .rax), 3⟩),
   ([0x72,0x2d], ⟨.jcc .b 45, 2⟩),
   ([0x49,0x39,0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x72,0x28], ⟨.jcc .b 40, 2⟩),
   ([0x4c,0x8d,0x0c,0x08], ⟨.lea .q .r9 {base := some .rax, index := some .rcx}, 4⟩),
   ([0x4c,0x8d,0x54,0x07,0x08], ⟨.lea .q .r10 {base := some .rdi, index := some .rax, disp := 8}, 5⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x74,0x14], ⟨.jcc .e 20, 2⟩),
   ([0x44,0x8a,0x1e], ⟨.mov .b (.reg .r11) (.mem {base := some .rsi}), 3⟩),
   ([0x45,0x88,0x1a], ⟨.mov .b (.mem {base := some .r10}) (.reg .r11), 3⟩),
   ([0x48,0x83,0xc6,0x01], ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩),
   ([0x49,0x83,0xc2,0x01], ⟨.bin .add .q (.reg .r10) (.imm 1), 4⟩),
   ([0x48,0x83,0xe9,0x01], ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩),
   ([0x75,0xec], ⟨.jcc .ne (-20), 2⟩),
   ([0x4c,0x89,0x0f], ⟨.mov .q (.mem {base := some .rdi}) (.reg .r9), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8,0x01,0,0,0], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0,3,6,12,15,17,20,22,26,31,34,36,39,42,46,50,54,56,59,61,62,67]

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
  | .mov .q _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .b _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .mov .b (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 1)⟩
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
    (s.cpu.mem.readSize .q r.rdi).toNat, (s.cpu.mem.readSize .q r.rdx).toNat⟩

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
  geometry : Geometry os.profile (key l s)
  borrowed : Borrowed os.profile (key l s) s.outside
  image : Image l.actualEntry s
  returnExec : s.executable (continuation l)
  returnCanonical : canonical (continuation l) = true
  canonicalStack : ∀ i ≤ 8, canonical (atOffset s.cpu.regs.rsp i) = true
  canonicalCode : ∀ i < X86_64.image.length, canonical (atOffset l.actualEntry i) = true
  read : ∀ r ∈ [countRegion (key l s), sourceRegion (key l s), lengthRegion (key l s),
      stackRegion os.profile (key l s)], ∀ a, r.Contains a → s.readable a ∧ canonical a = true
  write : ∀ a, (stateRegion (key l s)).Contains a → s.writable a ∧ canonical a = true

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

end Quic.AppendIn.Leaf.X86_64
