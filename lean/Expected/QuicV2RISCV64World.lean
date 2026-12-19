import Models.RISCV64Resident
import Expected.QuicV2RISCV64Restore
import Expected.QuicVgetRISCV64Baseline
import Expected.QuicV2Baseline

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

structure Guest where
  l : Load .linuxRV
  s : RAMMachine
  stack : Address
  wire : Address
  count : Address
  out : Address
  saved : Nat → Address
  phys : Address → Address
  lease : Registered.Lease
  status : BitVec 64
  upper : BitVec 16

def Guest.read (g : Guest) (m : RAMMachine) (p : Address) := (m.mem[(g.phys p).toNat]?).getD 0
def Guest.view (g : Guest) (m : RAMMachine) : LinuxMapping :=
  ⟨g.read m,g.lease.executable,g.lease.readable⟩
def Guest.word (g : Guest) (m : RAMMachine) (p : Address) := mappedBytes (g.view m) p 8
def Guest.n (g : Guest) := g.word g.s g.count
def Guest.key (g : Guest) := Registered.publicKey g.l g.stack g.wire g.count g.out g.n (g.read g.s)
def Guest.input (g : Guest) := wireBytes g.n (g.read g.s) g.wire
def Guest.base (g : Guest) := g.l.actualEntry
def Guest.leaf (g : Guest) := Linked.leaf g.l
def Guest.resume (g : Guest) := Linked.resume g.l
def Guest.fp (g : Guest) := frameStack g.stack
def slot (g : Guest) (i : Nat) := relativeAddress g.fp i
def outAt (g : Guest) (i : Nat) := relativeAddress g.out i
def savePhys (g : Guest) (i : Nat) := g.phys (slot g (8 * i))
def saved (g : Guest) := saveState g.s g.base g.stack (savePhys g) g.saved 13

def writable (g : Guest) (p : Address) :=
  (∃ i < 160, p = slot g i) ∨ (∃ i < 24, p = outAt g i)
def writer (g : Guest) (p : Address) :=
  (∃ i < 20, p = slot g (8 * i)) ∨ (∃ i < 3, p = outAt g (8 * i))
def changed (r : Register) : Prop :=
  ScratchRegister r ∨ r ∈ [.x1,.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def Outside (g : Guest) (n i : Nat) : Prop :=
  (∀ j < 160, i ≠ (g.phys (slot g j)).toNat) ∧ (∀ j < n, i ≠ (g.phys (outAt g j)).toNat)
def MemoryFrame (g : Guest) (m : RAMMachine) (n : Nat) :=
  ∀ i, Outside g n i → m.mem[i]? = g.s.mem[i]?

structure Frame (g : Guest) (m : RAMMachine) : Prop where
  regs : ∀ r, ¬ changed r → m.regs.get? r = g.s.regs.get? r
  ram : MemoryFrame g m 24
  retains : RetainsRAM g.s m

def readable (g : Guest) (p : Address) (w : Nat) :=
  (p = g.count ∧ w = 8) ∨ (w = 1 ∧ ∃ j < g.n.toNat, p = relativeAddress g.wire j) ∨
  (w = 8 ∧ ∃ j < 20, p = slot g (8*j)) ∨ (w = 1 ∧ ∃ j < 8, p = slot g (112+j))

def leafScope (g : Guest) (p : Address) (w : Nat) (kind : MemoryAccessType mem_payload) :=
  (kind = .InstructionFetch () ∧ (w = 4 ∨ w = 2) ∧ ∃ j < 62, p = relativeAddress g.leaf j) ∨
  (kind = .Load .Data ∧ ((p = g.count ∧ w = 8) ∨
    (w = 1 ∧ ∃ j < g.n.toNat, p = relativeAddress g.wire j) ∨
    (w = 8 ∧ p = slot g 120) ∨ (w = 1 ∧ ∃ j < 8, p = slot g (112+j))))

def protect (g : Guest) (i : Nat) := ∀ j < 16, i ≠ (g.phys (slot g (128+j))).toNat

def context (g : Guest) (m : RAMMachine) (p c target : Address) (mode : SATPMode) :
    Quic.Vget.RISCV64.Context where
  mapping := g.view m
  footprint := protect g
  scope := leafScope g
  initial := m
  base := g.leaf
  input := p
  capacity := c
  output := slot g 128
  physical := g.phys (slot g 128)
  target := target
  stack := g.fp
  upper := g.upper
  status := g.status
  mode := mode

structure Grants (g : Guest) : Prop where
  owned : Registered.Owned .linuxRV g.key g.lease
  loaded : Linked.loaded g.l (g.read g.s) g.lease.executable (Registered.frame .linuxRV g.key)
    ⟨g.out,24⟩ (bytes.map UInt8.ofBitVec) (Quic.Vget.RISCV64.imageBytes.map UInt8.ofBitVec)
  padding : g.read g.s (g.base+186) = 0x13 ∧ g.read g.s (g.base+187) = 0
  pc : g.s.regs.get? .PC = some g.base
  ra : g.s.regs.get? .x1 = some g.resume
  sp : g.s.regs.get? .x2 = some g.stack
  src : g.s.regs.get? .x10 = some g.wire
  size : g.s.regs.get? .x11 = some g.count
  dest : g.s.regs.get? .x12 = some g.out
  original : ∀ i : Fin 13, g.s.regs.get? (restoreRegister i) = some (restoreValue i (g.saved i.val))
  even : ∀ i < 93, Sail.BitVec.access (relativeAddress g.base (2 * i)) 0 = 0#1
  linkEven : Sail.BitVec.access g.resume 0 = 0#1
  leafAligned : Sail.BitVec.access g.leaf 0 = 0#1
  leafEven : g.leaf.toNat % 2 = 0
  away : 186 ≤ (g.resume-g.base).toNat ∧ 60 ≤ (g.resume-g.leaf).toNat
  aligned : g.fp.toNat % 16 = 0
  unique : ∀ p q, writable g p → writable g q → g.phys p = g.phys q → p = q
  linear : ∀ p, writer g p → ∀ j < 8, g.phys (relativeAddress p j) = relativeAddress (g.phys p) j
  resultLinear : ∀ j < 16, g.phys (slot g (128+j)) = relativeAddress (g.phys (slot g 128)) j
  resultRegion : (Baseline.Region.mk (g.phys (slot g 128)) 16).Valid
  immutable : ∀ r ∈ Registered.inputRegions g.key, ∀ i < r.size, Outside g 24 (g.phys (relativeAddress r.base i)).toNat
  codeRegion : (Baseline.Region.mk g.leaf 60).Valid
  codeApart : (Baseline.Region.mk g.leaf 60).Disjoint ⟨slot g 128,16⟩
  initialSave : SaveChainEntry g.s g.base g.stack (savePhys g) g.saved
  misa : g.s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : g.s.regs.get? .senvcfg = some 0#64
  machine : g.s.regs.get? .menvcfg = some 0#64
  privilege : g.s.regs.get? .cur_privilege = some .User
  statusReg : g.s.regs.get? .mstatus = some g.status
  mp : _get_Mstatus_MPRV g.status = 0#1
  mode : ∀ m, Frame g m → ∃ mode, (translationMode .User).run m = .ok mode m
  zca : ∀ m, Frame g m → (currentlyEnabled .Ext_Zca).run m = .ok true m
  landing : ∀ m, Frame g m → (currentlyEnabled .Ext_Zicfilp).run m = .ok false m
  instruction : ∀ m, Frame g m → ∀ site ∈ sites,
    InitialFetchGranules (g.view m) m (relativeAddress g.base site.offset)
      (halfword site.offset) (halfword (site.offset+2))
  read : ∀ m, Frame g m → ∀ p w, readable g p w →
    OrdinaryRead (g.view m) m p w (.Load .Data) ∧
    (transform_effective_address (.Virtaddr p) (.Load .Data)).run m = .ok (.Virtaddr p) m
  byte : ∀ m, Frame g m → ∀ j < 8, let p := slot g (112+j)
    OrdinaryByteWrite m p (g.phys p)
  word : ∀ m, Frame g m → ∀ p, writer g p → OrdinaryWordWrite m p (g.phys p)
  leafRAM : ∀ m, Frame g m → StableOrdinaryRAM m (g.view m) (protect g) (leafScope g)
  leafWord : ∀ m, Frame g m → StableWordRAM m (protect g)
  leafCode : ∀ m, Frame g m → ∀ off ∈ Quic.Vget.RISCV64.sites,
    InitialFetchGranules (g.view m) m (relativeAddress g.leaf off)
      (Quic.Vget.RISCV64.halfword off)
      (if off = 58 then g.upper else Quic.Vget.RISCV64.halfword (off+2))

end Quic.V2.RISCV64
