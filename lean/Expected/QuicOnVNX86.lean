import X86.Semantics
import Expected.QuicOnVNContract

namespace Quic.OnVN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def encodings : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x12], ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x85,0xd2], ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩),
   ([0x0f,0x84,0x84,0,0,0], ⟨.jcc .e 132, 6⟩),
   ([0xf6,0xc2,0x03], ⟨.bin .test .b (.reg .rdx) (.imm 3), 3⟩),
   ([0x75,0x7f], ⟨.jcc .ne 127, 2⟩),
   ([0x48,0x83,0x7e,0x10,0], ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 16}) (.imm 0), 5⟩),
   ([0x75,0x78], ⟨.jcc .ne 120, 2⟩),
   ([0x48,0x83,0x7e,0x08,0x01], ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 1), 5⟩),
   ([0x75,0x71], ⟨.jcc .ne 113, 2⟩),
   ([0x48,0x8b,0x4e,0x48], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 72}), 4⟩),
   ([0xf7,0xc1,0,0x18,0,0], ⟨.bin .test .d (.reg .rcx) (.imm 6144), 6⟩),
   ([0x75,0x65], ⟨.jcc .ne 101, 2⟩),
   ([0x81,0x3f,0,0,0,0x01], ⟨.bin .cmp .d (.mem {base := some .rdi}) (.imm 0x1000000), 6⟩),
   ([0x74,0x5d], ⟨.jcc .e 93, 2⟩),
   ([0x48,0x83,0xc7,0x04], ⟨.bin .add .q (.reg .rdi) (.imm 4), 4⟩),
   ([0x48,0x83,0xea,0x04], ⟨.bin .sub .q (.reg .rdx) (.imm 4), 4⟩),
   ([0x75,0xee], ⟨.jcc .ne (-18), 2⟩),
   ([0x48,0x83,0xc9,0x04], ⟨.bin .or .q (.reg .rcx) (.imm 4), 4⟩),
   ([0x48,0x81,0xe1,0xff,0xfd,0xff,0xff], ⟨.bin .and .q (.reg .rcx) (.imm (-513)), 7⟩),
   ([0x48,0x89,0x4e,0x48], ⟨.mov .q (.mem {base := some .rsi, disp := 72}) (.reg .rcx), 4⟩),
   ([0x48,0xc7,0x46,0x08,0x04,0,0,0], ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 4), 8⟩),
   ([0x48,0xc7,0x46,0x50,0,0,0,0], ⟨.mov .q (.mem {base := some .rsi, disp := 80}) (.imm 0), 8⟩),
   ([0x48,0xc7,0x46,0x58,0x07,0,0,0], ⟨.mov .q (.mem {base := some .rsi, disp := 88}) (.imm 7), 8⟩),
   ([0x48,0xc7,0x86,0xf8,0x08,0,0,0,0,0,0], ⟨.mov .q (.mem {base := some .rsi, disp := 2296}) (.imm 0), 11⟩),
   ([0x48,0xc7,0x86,0x00,0x09,0,0,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rsi, disp := 2304}) (.imm (-1)), 11⟩),
   ([0x48,0xc7,0x86,0x20,0x09,0,0,0,0,0,0], ⟨.mov .q (.mem {base := some .rsi, disp := 2336}) (.imm 0), 11⟩),
   ([0x48,0xc7,0x86,0x28,0x09,0,0,0xff,0xff,0xff,0xff], ⟨.mov .q (.mem {base := some .rsi, disp := 2344}) (.imm (-1)), 11⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat :=
  [0,3,6,12,15,17,22,24,29,31,35,41,43,49,51,55,59,61,65,72,76,84,92,100,111,122,133,144,146]

def decoder (b : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == b)).map Prod.snd

def width (offset : Nat) : Nat :=
  ((encodings[offsets.idxOf offset]?).map (fun row => row.1.length)).getD 0

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decoder ((List.range (width (s.rip - base).toNat)).map
    (fun i => UInt8.ofBitVec (s.mem.read (atOffset s.rip i))))

def observe (i : Instr) (s : Cpu) : Observation :=
  let fetchEvent := Quic.Put24.Contract.Event.mk .fetch s.rip i.len
  let next := atOffset s.rip i.len
  match i.op with
  | .mov .q _ (.mem ea) | .bin .cmp .q (.mem ea) _ =>
    ⟨fetchEvent, some (ea.addr s next, 8), none⟩
  | .bin .cmp .d (.mem ea) _ => ⟨fetchEvent, some (ea.addr s next, 4), none⟩
  | .mov .q (.mem ea) _ => ⟨fetchEvent, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨fetchEvent, some (s.regs.rsp, 8), none⟩
  | _ => ⟨fetchEvent, none, none⟩

structure State where
  cpu : Cpu
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

/-- Decode the live memory at the current instruction pointer and stop on the first return. -/
inductive Steps (base resume : Val) : State → List Observation → State → Prop where
  | returned (s : State) : s.cpu.rip = resume → Steps base resume s [] s
  | step {s t : State} {i : Instr} {rest : List Observation} :
      s.cpu.rip ≠ resume → s.cpu.ms = none → fetch base s.cpu = some i →
      (∀ j < i.len, s.executable (atOffset s.cpu.rip j)) →
      Steps base resume { s with cpu := X86.step i s.cpu } rest t →
      Steps base resume s (observe i s.cpu :: rest) t

def key {p : Profile} (l : Load p) (s : State) : Public :=
  let r := s.cpu.regs
  let c := readConnection (s.cpu.mem.readSize .q) r.rsi
  ⟨l.actualEntry, returnAddress l, r.rdi, r.rsi, r.rdx, r.rsp,
    wireBytes (UInt8.ofBitVec ∘ s.cpu.mem.read) r.rdi (s.cpu.mem.readSize .q r.rdx).toNat,
    c.role, c.state, c.flags &&& 6144⟩

def Image (base : Val) (s : State) : Prop :=
  ∀ j < image.length, s.cpu.mem.read (atOffset base j) = image[j]!.toBitVec ∧
    s.executable (atOffset base j)

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall = linkedCall os.profile
  pc : s.cpu.rip = l.actualEntry
  live : s.cpu.ms = none
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = returnAddress l
  stackAlign : s.cpu.regs.rsp.toNat % 16 = 8
  geometry : Geometry os.profile (key l s)
  loan : ∃ outside, Borrowed os.profile (key l s) outside
  image : Image l.actualEntry s
  returnExec : s.executable (returnAddress l)
  returnCanonical : canonical (returnAddress l) = true
  canonicalStack : ∀ i ≤ 8, canonical (atOffset s.cpu.regs.rsp i) = true
  canonicalCode : ∀ i < X86_64.image.length, canonical (atOffset l.actualEntry i) = true
  read : ∀ r ∈ [versionsRegion (key l s), conn (key l s), extent (key l s), stack os.profile (key l s)],
    ∀ a, r.Contains a → s.readable a ∧ canonical a = true
  write : ∀ a, (conn (key l s)).Contains a → s.writable a

def applyWrites (s : State) (writes : List (Nat × Word)) : Mem :=
  writes.foldl (fun m (i,w) => m.writeSize .q (atOffset s.cpu.regs.rsi i) w) s.cpu.mem

def frame (s t : State) : Prop :=
  let r := t.cpu.regs
  let initialRegs := s.cpu.regs
  let saved := { r with
    rax := initialRegs.rax
    rcx := initialRegs.rcx
    rdx := initialRegs.rdx
    rdi := initialRegs.rdi
    rsp := initialRegs.rsp }
  {t.cpu with regs := saved, rip := s.cpu.rip, flags := s.cpu.flags, mem := s.cpu.mem, oracle := s.cpu.oracle} = s.cpu ∧
  t.cpu.flags.df = s.cpu.flags.df ∧ t.readable = s.readable ∧ t.writable = s.writable ∧
  t.executable = s.executable

def machine (os : OS) : Machine os.profile where
  State := State
  Memory := Mem
  image := image
  entry := Loaded os
  key := key
  run := fun l => Steps l.actualEntry (returnAddress l)
  initialMemory := (·.cpu.mem)
  status := (·.cpu.regs.rax)
  returned := fun l s t => t.cpu.rip = returnAddress l ∧ t.cpu.regs.rsp = atOffset s.cpu.regs.rsp 8 ∧
    t.cpu.ms = none ∧ frame s t
  read := fun s => s.cpu.mem.readSize .q
  applyWrites := applyWrites
  normalEvents := fun trace => ∀ e ∈ trace, e.fetch.kind = .fetch

def LinuxEqual : Prop := Baseline.Equal (machine .linux).Requirements
def MacosEqual : Prop := Baseline.Equal (machine .macos).Requirements
def WindowsEqual : Prop := Baseline.Equal (machine .windows).Requirements

end Quic.OnVN.X86_64
