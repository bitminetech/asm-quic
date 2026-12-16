import Models.RISCV64Resident
import Expected.QuicOnVNRISCV64

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def prefixBytes : List (BitVec 8) := [0x83, 0x32, 0x86, 0x00, 0x33, 0x05, 0x55, 0x00]

def prefixHalfword (i : Nat) : BitVec 16 := prefixBytes[i+1]! ++ prefixBytes[i]!

def offsetWord (s : State) : Word := read s (atOffset (reg s.cpu .x12) 8)

def alignedInput (s : State) : Word × Word := (reg s.cpu .x10, offsetWord s)

def afterPrefix (s : State) : State :=
  let pc := atOffset (reg s.cpu .PC) 8
  let withOffset := put s.cpu .x5 (offsetWord s)
  let withCursor := put withOffset .x10 (reg s.cpu .x10 + offsetWord s)
  {s with cpu := put (put withCursor .nextPC pc) .PC pc}

def alignedKey (l : Load .linuxRV) (s : State) : Public := key l (afterPrefix s)

structure AlignedLoaded (l : Load .linuxRV) (s : State) : Prop where
  linkEntry : l.linkedEntry = alignedLinkedEntry .linuxRV
  linkCall : l.linkedCall = linkedCall .linuxRV
  pc : s.cpu.regs.get? .PC = some l.actualEntry
  aligned : l.actualEntry.toNat % 4 = 0
  registers : ∀ r ∈ [.x5, .x10, .x12], regPresent s.cpu r
  misa : s.cpu.regs.get? .misa = some 0x800000000014112d
  user : s.cpu.regs.get? .cur_privilege = some .User
  mstatus : ∃ bits : Word, s.cpu.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∀ live, ControlsAgree s.cpu live →
    ∃ mode, (translationMode .User).run live = .ok mode live
  fetch : ∀ live, ResidentFrame s.footprint s.cpu live → ∀ i ∈ [0,4],
    InitialFetchGranules (view s live) live (atOffset l.actualEntry i)
      (prefixHalfword i) (prefixHalfword (i+2))
  descriptor : ∀ live, ResidentFrame s.footprint s.cpu live → ∀ i ∈ [0,8],
    let a := atOffset (reg s.cpu .x12) i
    OrdinaryRead (view s live) live a 8 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr a) (.Load .Data)).run live = .ok (.Virtaddr a) live
  geometry : ∃ accessible,
    AlignedGeometry .linuxRV (alignedKey l s) (alignedInput s).1 (alignedInput s).2 accessible ∧
    (∀ a, (datagramRegion (alignedInput s).1 accessible).Contains a → s.readable a) ∧
    ∃ outside, AlignedBorrowed .linuxRV (alignedKey l s) (alignedInput s).1 accessible outside
  body : ∃ sub : Load .linuxRV, sub.actualEntry = atOffset l.actualEntry 8 ∧
    sub.actualCall = l.actualCall ∧ Loaded sub (afterPrefix s)

def prefixObserve (s : RAMMachine) (pc : Word) (first : Bool) : Observation :=
  ⟨⟨.fetch, pc, 4⟩, if first then some (atOffset (reg s .x12) 8, 8) else none, none⟩

def AlignedSteps (l : Load .linuxRV) (s : State) (events : List Observation) (t : State) : Prop :=
  ∃ n i m j middle body tail,
    s.cpu.regs.get? .PC = some l.actualEntry ∧ l.actualEntry ≠ returnAddress l ∧
    fetchDecode.run s.cpu = .ok (some (n,i)) s.cpu ∧
    (retireFetched execute).run s.cpu = .ok true middle ∧
    middle.regs.get? .PC = some (atOffset l.actualEntry 4) ∧
    atOffset l.actualEntry 4 ≠ returnAddress l ∧
    fetchDecode.run middle = .ok (some (m,j)) middle ∧
    (retireFetched execute).run middle = .ok true body ∧
    Steps (atOffset l.actualEntry 8) (returnAddress l) {s with cpu := body} tail t ∧
    events = prefixObserve s.cpu l.actualEntry true ::
      prefixObserve middle (atOffset l.actualEntry 4) false :: tail

def alignedMachine : Machine .linuxRV :=
  machine.WithPrefix (prefixBytes.map UInt8.ofBitVec)
    AlignedLoaded alignedKey AlignedSteps

def LinuxAlignedEqual : Prop := Baseline.Equal (alignedMachine.AlignedRequirements alignedInput)

end Quic.OnVN.RISCV64
