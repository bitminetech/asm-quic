import Expected.QuicDerTakeRISCV64Baseline
import Expected.QuicDerTakeAligned

noncomputable section
namespace Quic.DerTake.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def prefixBytes : List (BitVec 8) := [0x83, 0x32, 0x86, 0x00, 0x33, 0x05, 0x55, 0x00]

def prefixHalfword (i : Nat) : BitVec 16 := prefixBytes[i+1]! ++ prefixBytes[i]!

def offsetWord (s : Guest) : Address := mappedBytes s.mapping (address s.countPointer 8) 8

def midway (l : Load .linuxRV) (s : Guest) : RAMMachine :=
  advance s.machine .x5 (offsetWord s) (address l.actualEntry 4)

def afterPrefix (l : Load .linuxRV) (s : Guest) : Guest :=
  let cursor := s.span + offsetWord s
  {s with machine := advance (midway l s) .x10 cursor (address l.actualEntry 8), span := cursor}

def alignedKey (l : Load .linuxRV) (s : Guest) : Public :=
  key l (afterPrefix l s)

def PrefixScope (l : Load .linuxRV) (s : Guest) (a : Address) (n : Nat)
    (kind : MemoryAccessType mem_payload) : Prop :=
  (kind = .InstructionFetch () ∧
    ((∃ i ∈ [0,4], a = address l.actualEntry i ∧ (n = 2 ∨ n = 4)) ∨
     ∃ i ∈ [0,4], a = address l.actualEntry i + 2 ∧ n = 2)) ∨
  kind = .Load .Data ∧ a = address s.countPointer 8 ∧ n = 8

structure AlignedLoaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
  pc : s.machine.regs.get? .PC = some l.actualEntry
  aligned : l.actualEntry.toNat % 4 = 0
  atBase : s.machine.regs.get? .x10 = some s.span
  atExtent : s.machine.regs.get? .x12 = some s.countPointer
  misa : s.machine.regs.get? .misa = some 0x800000000014112d
  user : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ bits : Address, s.machine.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  translationMode : ∃ m, (LeanRV64D.Functions.translationMode .User).run s.machine = .ok m s.machine
  supervisor : s.machine.regs.get? .senvcfg = some 0#64
  machineConfig : s.machine.regs.get? .menvcfg = some 0#64
  fetch : ∀ i ∈ [0,4], InitialFetchGranules s.mapping s.machine (address l.actualEntry i)
      (prefixHalfword i) (prefixHalfword (i+2))
  offsetRead : ReadGrant s.mapping s.machine (address s.countPointer 8) 8
  stableRead : StableOrdinaryRAM s.machine s.mapping s.footprint (PrefixScope l s)
  geometry : ∃ accessible,
    AlignedGeometry .linuxRV (alignedKey l s) s.span (offsetWord s) accessible ∧
    (∀ j < accessible, ReadGrant s.mapping s.machine (address s.span j) 1)
  body : ∃ sub : Load .linuxRV, sub.actualEntry = address l.actualEntry 8 ∧
    sub.actualCall = l.actualCall ∧ Loaded sub (afterPrefix l s)

def AlignedRun (l : Load .linuxRV) (s : Guest) (events : List Access) (t : Guest) : Prop :=
  (∃ m, t = {afterPrefix l s with machine := m} ∧
    Executes events s.machine m ∧ m.regs.get? .PC = some (callReturn l)) ∧
  (∀ e ∈ events, e.pc ≠ callReturn l)

def alignedModel : Model .linuxRV :=
  withPrefix registered (prefixBytes.map UInt8.ofBitVec) AlignedLoaded alignedKey AlignedRun
    registered.abi

def LinuxAlignedExpected : Prop := Baseline.Equal (requirements alignedModel)

end Quic.DerTake.RISCV64
