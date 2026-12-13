import Expected.QuicDerTakeX86_64Baseline
import Expected.QuicDerTakeAligned

namespace Quic.DerTake.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

def prefixImage : List UInt8 := [0x48, 0x03, 0x7a, 0x08]

def prefixInstruction : Instr :=
  ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rdx, disp := 8}), 4⟩

def prefixFetch (s : Cpu) : Option Instr :=
  let actual := (List.range 4).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i)))
  if actual = prefixImage then some prefixInstruction else none

def offsetWord (s : Cpu) : Address := s.mem.readSize .q (address s.regs.rdx 8)

def afterPrefix (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rdi := s.regs.rdi + offsetWord s}
    flags := Flags.add .q s.regs.rdi (offsetWord s) s.flags
    rip := address s.rip 4}

def alignedKey {os : OS} (l : Load os.profile) (s : Cpu) : Public :=
  key (os := os) l (afterPrefix s)

def prefixObserve (s : Cpu) (i : Instr) : Access :=
  match i.op with
  | .bin .add .q _ (.mem ea) => ⟨s.rip, some (ea.addr s (address s.rip i.len), 8), none⟩
  | _ => observe i s

structure AlignedLoaded (os : OS) (l : Load os.profile) (s : Cpu) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  pc : s.rip = l.actualEntry
  image : ∀ j < prefixImage.length,
    s.mem.read (address l.actualEntry j) = prefixImage[j]!.toBitVec ∧
    canonical (address l.actualEntry j) = true
  geometry : ∃ accessible,
    AlignedGeometry os.profile (alignedKey (os := os) l s) s.regs.rdi (offsetWord s) accessible ∧
    (∀ a, (region s.regs.rdi accessible).Contains a → canonical a = true) ∧
    (∀ a, (descriptor (alignedKey (os := os) l s)).Contains a → canonical a = true)
  body : ∃ sub : Load os.profile, sub.actualEntry = address l.actualEntry 4 ∧
    sub.actualCall = l.actualCall ∧ Loaded os sub (afterPrefix s)

def AlignedRun {os : OS} (l : Load os.profile) (s : Cpu) (events : List Access) (t : Cpu) : Prop :=
  ∃ i mid tail,
    s.rip = l.actualEntry ∧ s.rip ≠ callReturn l ∧ s.ms = none ∧
    prefixFetch s = some i ∧ mid = step i s ∧
    Executes (address l.actualEntry 4) tail mid t ∧ t.rip = callReturn l ∧
    (∀ e ∈ tail, e.pc ≠ callReturn l) ∧ events = prefixObserve s i :: tail

def AlignedFrame (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rdi → r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 →
    r ≠ .r11 → r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def alignedModel (os : OS) : Model os.profile :=
  withPrefix (registered os) prefixImage (AlignedLoaded os) (alignedKey (os := os))
    (AlignedRun (os := os)) fun l s t =>
      t.rip = callReturn l ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ AlignedFrame s t

def LinuxAlignedExpected : Prop := Equal (requirements (alignedModel .linux))
def WindowsAlignedExpected : Prop := Equal (requirements (alignedModel .windows))
def MacosAlignedExpected : Prop := Equal (requirements (alignedModel .macos))

end Quic.DerTake.X86_64
