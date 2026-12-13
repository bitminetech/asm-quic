import Expected.QuicTlsAppendX86_64
import Expected.QuicTlsAppendAligned

namespace Quic.TlsAppend.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

def prefixImage : List UInt8 := [0x48, 0x03, 0x72, 0x08]

def prefixInstruction : Instr :=
  ⟨.bin .add .q (.reg .rsi) (.mem {base := some .rdx, disp := 8}), 4⟩

def prefixFetch (s : State) : Option Instr :=
  let actual := (List.range 4).map (fun i => UInt8.ofBitVec (s.cpu.mem.read (atOffset s.cpu.rip i)))
  if actual = prefixImage then some prefixInstruction else none

def offsetWord (s : State) : Address := s.cpu.mem.readSize .q (atOffset s.cpu.regs.rdx 8)

def afterPrefix (s : State) : State :=
  let cpu := s.cpu
  {s with cpu := {cpu with
    regs := {cpu.regs with rsi := cpu.regs.rsi + offsetWord s},
    flags := Flags.add .q cpu.regs.rsi (offsetWord s) cpu.flags, rip := atOffset cpu.rip 4}}

def alignedKey {os : OS} (l : Load os.profile) (s : State) : Public :=
  {key l (afterPrefix s) with
    extent := (offsetWord s).toNat + s.extent,
    sourceBase := some s.cpu.regs.rsi, sourceOffset := (offsetWord s).toNat}

def prefixObserve (s : State) (i : Instr) : Access :=
  match i.op with
  | .bin .add .q _ (.mem ea) => ⟨s.cpu.rip, i.len, some (ea.addr s.cpu (atOffset s.cpu.rip i.len), 8), none⟩
  | _ => observe i s.cpu

structure AlignedLoaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = alignedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  pc : s.cpu.rip = l.actualEntry
  image : ∀ j < prefixImage.length,
    s.cpu.mem.read (atOffset l.actualEntry j) = prefixImage[j]!.toBitVec ∧
    s.executable (atOffset l.actualEntry j) ∧ canonical (atOffset l.actualEntry j) = true
  geometry : AlignedGeometry os.profile (alignedKey (os := os) l s)
  borrowed : AlignedBorrowed os.profile (alignedKey (os := os) l s) s.outside
  readable : ∀ r ∈ [window (alignedKey (os := os) l s), descriptor (alignedKey (os := os) l s)],
    ∀ a, r.Contains a → s.readable a ∧ canonical a = true
  body : ∃ sub : Load os.profile, sub.actualEntry = atOffset l.actualEntry 4 ∧
    sub.actualCall = l.actualCall ∧ Loaded os sub (afterPrefix s)

def AlignedRun {os : OS} (l : Load os.profile) (s : State) (events : List Access) (t : State) : Prop :=
  ∃ i mid tail,
    s.cpu.rip = l.actualEntry ∧ s.cpu.rip ≠ continuation l ∧ s.cpu.ms = none ∧
    prefixFetch s = some i ∧ (∀ j < i.len, s.executable (atOffset s.cpu.rip j)) ∧
    mid = {s with cpu := X86.step i s.cpu} ∧
    Steps (atOffset l.actualEntry 4) (continuation l) mid tail t ∧ events = prefixObserve s i :: tail

def registered (os : OS) : Model os.profile :=
  alignedModel (machine os) prefixImage (AlignedLoaded os) (alignedKey (os := os)) (AlignedRun (os := os))

def LinuxAlignedExpected : Prop := Equal (requirements (registered .linux))
def WindowsAlignedExpected : Prop := Equal (requirements (registered .windows))
def MacosAlignedExpected : Prop := Equal (requirements (registered .macos))

end Quic.TlsAppend.X86_64
