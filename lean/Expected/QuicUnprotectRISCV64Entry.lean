import Expected.QuicUnprotectMemory
import Expected.QuicInitialDeriveRISCV64Outcome
import Expected.QuicExpandLabelRISCV64Outcome
import Expected.QuicUnprotectRISCV64Program
import Expected.QuicHkdfExtractRISCV64Trace
import Expected.QuicTlsHashRISCV64Registered
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}



def offset (a : Address) (i : Nat) := a + BitVec.ofNat 64 i
def outer (p : Placement) (s : RAMMachine) := owns p (stackPointer s - 128) 128
def snapshot (s : RAMMachine) (i : Nat) := (savedGpr s i).getD 0

def copyPC (base : Address) := base-4464
def childPC (base : Address) := base-1088
def maskPC (base : Address) := base-768
def keys (s : RAMMachine) := (s.regs.get? .x10).getD 0
def buf (s : RAMMachine) := (s.regs.get? .x11).getD 0
def pn (s : RAMMachine) := (s.regs.get? .x12).getD 0
def total (s : RAMMachine) := (s.regs.get? .x13).getD 0
def work (s : RAMMachine) := (s.regs.get? .x14).getD 0
def bottom (s : RAMMachine) := stackPointer s - 1824
def pointers (s : RAMMachine) : Args := ⟨keys s,buf s,pn s,total s,work s⟩
def stack (s : RAMMachine) := stackPointer s - 128
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 1824 i ∨ owns p (buf s) (total s).toNat i ∨ owns p (work s+3368) 32 i

def rangeAt (start : Address) (size : Nat) (a : Address) (n : Nat) :=
  (n = 1 ∨ n = 8) ∧ ∃ i, i+n ≤ size ∧ a = offset start i ∧ a.toNat % n = 0

def writeAt (_p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  rangeAt (stack s) 128 a n ∨ rangeAt (buf s) (total s).toNat a n ∨ rangeAt (work s+3368) 32 a n

def readAt (p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  writeAt p s a n

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 362 ≤ 2^64
  loaded : ∀ i, i < 362 → (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i, i < 362 → ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  keysAt : s.regs.get? .x10 = some (keys s)
  bufAt : s.regs.get? .x11 = some (buf s)
  pnAt : s.regs.get? .x12 = some (pn s)
  totalAt : s.regs.get? .x13 = some (total s)
  workAt : s.regs.get? .x14 = some (work s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 1824 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  buffers : Buffers (bottom s) 1824 (pointers s)
  unique : ∀ a b, writes p s (p.physical a).toNat → p.physical a = p.physical b → a = b
  contiguous : ∀ a n, writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 362 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt p s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt p s a n → StoreGrant t a (p.physical a) n

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ pointers s = pointers t ∧ link s = link t

end Quic.Unprotect.RISCV64
