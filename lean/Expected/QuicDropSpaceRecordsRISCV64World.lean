import Models.RISCV64Resident
import Expected.QuicDropSpaceRecordsRISCV64Restore
import Expected.QuicDropSpaceRecordsBaseline
import Expected.QuicVgetRISCV64Baseline

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

structure Guest where
  l : Load .linuxRV
  a : Input
  layout : Layout a.q a.r
  s : RAMMachine
  saved : Nat → Address
  phys : Address → Address
  lease : Loan
  status : BitVec 64

def Guest.read (g : Guest) (m : RAMMachine) (p : Address) := (m.mem[(g.phys p).toNat]?).getD 0
def Guest.view (g : Guest) (m : RAMMachine) : LinuxMapping :=
  ⟨g.read m,g.lease.executable,g.lease.readable⟩
def Guest.word (g : Guest) (m : RAMMachine) (p : Address) := mappedBytes (g.view m) p 8
def Guest.key (g : Guest) := g.a.key
def Guest.base (g : Guest) := g.a.b.base
def Guest.resume (g : Guest) := g.a.b.ret
def Guest.stack (g : Guest) := g.a.b.sp
def Guest.out (g : Guest) := g.a.b.state
def Guest.extent (g : Guest) := g.a.b.extent
def Guest.fp (g : Guest) := frameStack g.stack
def slot (g : Guest) (i : Nat) := relativeAddress g.fp i
def outAt (g : Guest) (i : Nat) := relativeAddress g.out i
def savePhys (g : Guest) (i : Nat) := g.phys (slot g (8 * i))
def saved (g : Guest) := saveState g.s g.base g.stack (savePhys g) g.saved 13

def writable (g : Guest) (p : Address) :=
  (∃ i < 128, p = slot g i) ∨ (∃ i < g.extent, p = outAt g i)
def writer (g : Guest) (p : Address) :=
  (∃ i < 16, p = slot g (8 * i)) ∨ (∃ i, i+8 ≤ g.extent ∧ i % 8 = 0 ∧ p = outAt g i)
def ScratchRegister (r : Register) : Prop :=
  r ∈ [.PC,.nextPC,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]
def changed (r : Register) : Prop :=
  ScratchRegister r ∨ r ∈ [.x1,.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]
def Outside (g : Guest) (n i : Nat) : Prop :=
  (∀ j < 128, i ≠ (g.phys (slot g j)).toNat) ∧ (∀ j < n, i ≠ (g.phys (outAt g j)).toNat)
def MemoryFrame (g : Guest) (m : RAMMachine) (n : Nat) :=
  ∀ i, Outside g n i → m.mem[i]? = g.s.mem[i]?

structure Frame (g : Guest) (m : RAMMachine) : Prop where
  regs : ∀ r, ¬ changed r → m.regs.get? r = g.s.regs.get? r
  ram : MemoryFrame g m g.extent
  retains : RetainsRAM g.s m

def readable (g : Guest) (p : Address) (n : Nat) :=
  n = 8 ∧ (writer g p ∨ p = g.a.b.request ∨ p = g.a.b.request+8)

structure Grants (g : Guest) : Prop where
  valid : Valid .linuxRV g.a g.layout g.lease
  loaded : Loaded .linuxRV g.a.b g.l (g.read g.s) g.lease
  data : Mirrors (g.read g.s) g.a.b.ram g.a.data
  input : Mirrors (g.read g.s) g.a.b.input g.a.raw
  pc : g.s.regs.get? .PC = some g.base
  ra : g.s.regs.get? .x1 = some g.resume
  sp : g.s.regs.get? .x2 = some g.stack
  src : g.s.regs.get? .x10 = some g.out
  request : g.s.regs.get? .x11 = some g.a.b.request
  original : ∀ i : Fin 13, g.s.regs.get? (restoreRegister i) = some (restoreValue i (g.saved i.val))
  even : ∀ i < 123, Sail.BitVec.access (relativeAddress g.base (2 * i)) 0 = 0#1
  linkEven : Sail.BitVec.access g.resume 0 = 0#1
  codeAligned : g.base.toNat % 4 = 0
  away : 246 ≤ (g.resume-g.base).toNat ∧ 42 ≤ (g.resume-(g.base-672)).toNat ∧
    20 ≤ (g.resume-(g.base-2544)).toNat ∧ 42 ≤ (g.resume-(g.base-48)).toNat
  aligned : g.fp.toNat % 16 = 0
  unique : ∀ p q, writable g p → writable g q → g.phys p = g.phys q → p = q
  linear : ∀ p, writer g p → ∀ j < 8, g.phys (relativeAddress p j) = relativeAddress (g.phys p) j
  immutable : ∀ i < 16, Outside g g.extent (g.phys (relativeAddress g.a.b.request i)).toNat
  codeProtected : ∀ r ∈ Registered.blocks .linuxRV g.a.b, ∀ i < r.2.length,
    Outside g g.extent (g.phys (relativeAddress r.1 i)).toNat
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
  word : ∀ m, Frame g m → ∀ p, writer g p → OrdinaryWordWrite m p (g.phys p)

end Quic.DropSpaceRecords.RISCV64
