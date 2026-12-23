import Expected.QuicInitialInstallMemory
import Expected.QuicInitialDeriveRISCV64Outcome
import Expected.QuicExpandLabelRISCV64Outcome
import Expected.QuicInitialInstallRISCV64Program
import Expected.QuicHkdfExtractRISCV64Trace
import Expected.QuicTlsHashRISCV64Registered
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Quic.InitialDerive (literals)

def offset (a : Address) (i : Nat) := a + BitVec.ofNat 64 i
def outer (p : Placement) (s : RAMMachine) := owns p (stackPointer s - 224) 224
def snapshot (s : RAMMachine) (i : Nat) := (savedGpr s i).getD 0

def copyPC (base : Address) := base-44128
def childPC (base : Address) := base-41168
def conn (s : RAMMachine) := (s.regs.get? .x9).getD 0
def cid (s : RAMMachine) := (s.regs.get? .x10).getD 0
def count (p : Placement) (s : RAMMachine) := (mappedBytes (view p s) (cid s) 8).toNat
def roleWord (p : Placement) (s : RAMMachine) := mappedBytes (view p s) (conn s+16) 8
def bottom (s : RAMMachine) := stackPointer s - 2272
def pointers (base : Address) (s : RAMMachine) : Args :=
  ⟨conn s,cid s,childPC base+3872⟩
def stack (s : RAMMachine) := stackPointer s - 224
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 2272 i ∨ owns p (conn s+344) 8 i ∨ owns p (conn s+616) 96 i

def rangeAt (start : Address) (size : Nat) (a : Address) (n : Nat) :=
  (n = 1 ∨ n = 8) ∧ ∃ i, i+n ≤ size ∧ a = offset start i ∧ a.toNat % n = 0

def writeAt (_p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  rangeAt (stack s) 224 a n ∨ (a = conn s+344 ∧ n = 8)

def readAt (p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  writeAt p s a n ∨ (a = conn s+16 ∧ n = 8)

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 272 ≤ 2^64
  loaded : ∀ i, i < 272 → (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i, i < 272 → ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  connAt : s.regs.get? .x9 = some (conn s)
  cidAt : s.regs.get? .x10 = some (cid s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 2272 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  length : count p s ≤ 20
  roleOK : roleWord p s = 0 ∨ roleWord p s = 1
  buffers : Buffers (bottom s) 2272 (pointers base s)
  literal : Quic.ExpandLabel.collect (view p s).byteAt (childPC base+3872) 60 = literals
  cidAligned : (cid s).toNat % 8 = 0
  poolAligned : (childPC base+3872).toNat % 8 = 0
  connAligned : (conn s).toNat % 8 = 0
  unique : ∀ a b, writes p s (p.physical a).toNat → p.physical a = p.physical b → a = b
  contiguous : ∀ a n, writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 272 →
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

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ conn s = conn t ∧ cid s = cid t ∧
  link s = link t ∧ roleWord p s = roleWord p t ∧ count p s = count p t

end Quic.InitialInstall.RISCV64
