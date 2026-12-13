import Expected.QuicTlsAppendRISCV64
import Expected.QuicTlsAppendAligned

noncomputable section
namespace Quic.TlsAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def prefixBytes : List (BitVec 8) := [0x83, 0x32, 0x86, 0x00, 0xb3, 0x85, 0x55, 0x00]

def prefixHalfword (i : Nat) : BitVec 16 := prefixBytes[i+1]! ++ prefixBytes[i]!

def offsetAddress (s : Guest) : Word := atOffset (reg s.machine .x12) 8

def offsetWord (s : Guest) : Word := read64 s (offsetAddress s)

def advance (s : RAMMachine) (r : Register) (v : RegisterType r) (pc : Word) : RAMMachine :=
  put (put (put s .nextPC pc) r v) .PC pc

def midway (l : Load .linuxRV) (s : Guest) : RAMMachine :=
  advance s.machine .x5 (offsetWord s) (atOffset l.actualEntry 4)

def afterPrefix (l : Load .linuxRV) (s : Guest) : Guest :=
  {s with machine := advance (midway l s) .x11 (reg s.machine .x11 + offsetWord s) (atOffset l.actualEntry 8)}

def alignedKey (l : Load .linuxRV) (s : Guest) : Public :=
  {key l (afterPrefix l s) with
    extent := (offsetWord s).toNat + s.extent,
    sourceBase := some (reg s.machine .x11), sourceOffset := (offsetWord s).toNat}

structure AlignedLoaded (l : Load .linuxRV) (s : Guest) : Prop where
  identity : l.linkedEntry = alignedEntry .linuxRV ∧ l.linkedCall ∈ linkedCalls .linuxRV
  pc : s.machine.regs.get? .PC = some l.actualEntry
  entryAligned : l.actualEntry.toNat % 4 = 0
  registers : ∀ r ∈ [.x5, .x11, .x12], (s.machine.regs.get? r).isSome
  misa : s.machine.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.machine.regs.get? .senvcfg = some 0
  menvcfg : s.machine.regs.get? .menvcfg = some 0
  user : s.machine.regs.get? .cur_privilege = some .User
  mstatus : ∃ bits : Word, s.machine.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∀ m, ControlsAgree s.machine m →
    ∃ mode, (translationMode .User).run m = .ok mode m
  code : ∀ i < prefixBytes.length,
    liveByte s s.machine (atOffset l.actualEntry i) = prefixBytes[i]! ∧
    s.footprint (s.physicalAt (atOffset l.actualEntry i)).toNat
  fetchGrant : ∀ m, ProtectedFrame s.footprint s.machine m → ∀ i ∈ [0, 4],
    InitialFetchGranules (view s m) m (atOffset l.actualEntry i) (prefixHalfword i) (prefixHalfword (i+2))
  offsetRead : ∀ m, ProtectedFrame s.footprint s.machine m →
    OrdinaryRead (view s m) m (offsetAddress s) 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr (offsetAddress s)) (.Load .Data)).run m =
      .ok (.Virtaddr (offsetAddress s)) m
  offsetProtected : ∀ i < 8, s.footprint (s.physicalAt (atOffset (offsetAddress s) i)).toNat
  geometry : AlignedGeometry .linuxRV (alignedKey l s)
  borrowed : AlignedBorrowed .linuxRV (alignedKey l s) s.outside
  windowRead : ∀ i < (alignedKey l s).extent,
    let a := atOffset (reg s.machine .x11) i
    OrdinaryRead (view s s.machine) s.machine a 1 (.Load .Data)
  body : ∃ sub : Load .linuxRV, sub.actualEntry = atOffset l.actualEntry 8 ∧
    sub.actualCall = l.actualCall ∧ Loaded sub (afterPrefix l s)

def AlignedRun (l : Load .linuxRV) (s : Guest) (events : List Access) (t : Guest) : Prop :=
  Steps (continuation l) s.machine events t.machine ∧ {t with machine := s.machine} = s

def registered : Model .linuxRV :=
  alignedModel machine (prefixBytes.map UInt8.ofBitVec) AlignedLoaded alignedKey AlignedRun

def LinuxAlignedExpected : Prop := Equal (requirements registered)

end Quic.TlsAppend.RISCV64
