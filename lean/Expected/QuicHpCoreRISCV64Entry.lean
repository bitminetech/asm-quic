import Expected.QuicHpCoreMemory
import Expected.QuicInitialDeriveRISCV64Outcome
import Expected.QuicExpandLabelRISCV64Outcome
import Expected.QuicHpCoreRISCV64Program
import Expected.QuicHkdfExtractRISCV64Trace
import Expected.QuicTlsHashRISCV64Registered
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


def offset (a : Address) (i : Nat) := a + BitVec.ofNat 64 i
def outer (p : Placement) (s : RAMMachine) := owns p (stackPointer s - 208) 208
def snapshot (s : RAMMachine) (i : Nat) := (savedGpr s i).getD 0

def childPC (base : Address) := base+63696
def key (s : RAMMachine) := (s.regs.get? .x10).getD 0
def sample (s : RAMMachine) := (s.regs.get? .x11).getD 0
def mask (s : RAMMachine) := (s.regs.get? .x12).getD 0
def bottom (s : RAMMachine) := stackPointer s - 1696
def pointers (s : RAMMachine) : Args := ⟨key s,sample s,mask s⟩
def stack (s : RAMMachine) := stackPointer s - 208
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 1696 i ∨ owns p (mask s) 16 i

def rangeAt (start : Address) (size : Nat) (a : Address) (n : Nat) :=
  (n = 1 ∨ n = 8) ∧ ∃ i, i+n ≤ size ∧ a = offset start i ∧ a.toNat % n = 0

def writeAt (_p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  rangeAt (stack s) 208 a n ∨ rangeAt (mask s) 16 a n

def readAt (p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  writeAt p s a n ∨ rangeAt (sample s) 16 a n

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 122 ≤ 2^64
  loaded : ∀ i, i < 122 → (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i, i < 122 → ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  keyAt : s.regs.get? .x10 = some (key s)
  sampleAt : s.regs.get? .x11 = some (sample s)
  maskAt : s.regs.get? .x12 = some (mask s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 1696 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  buffers : Buffers (bottom s) 1696 (pointers s)
  unique : ∀ a b, writes p s (p.physical a).toNat → p.physical a = p.physical b → a = b
  contiguous : ∀ a n, writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 122 →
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
  stackPointer s = stackPointer t ∧ key s = key t ∧ sample s = sample t ∧ mask s = mask t ∧ link s = link t

end Quic.HpCore.RISCV64
