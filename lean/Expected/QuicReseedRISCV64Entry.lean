import Expected.QuicReseedMemory
import Expected.QuicTlsHashRISCV64Registered
import Expected.QuicReseedRISCV64Program

noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

def shaPC (base : Address) := base + 98 + 63582
def node (s : RAMMachine) := (s.regs.get? .x25).getD 0
def key (s : RAMMachine) := node s + 224
def entropy (s : RAMMachine) := (s.regs.get? .x10).getD 0
def stack (s : RAMMachine) := stackPointer s - 208
def block (s : RAMMachine) := stack s + 112
def inner (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (stack s-480) 480 i ∨ owns p (key s) 32 i
def outer (p : Placement) (s : RAMMachine) (i : Nat) := owns p (stack s) 208 i
def writes (p : Placement) (s : RAMMachine) (i : Nat) := outer p s i ∨ inner p s i

def writeAt (s : RAMMachine) (a : Address) (n : Nat) :=
  n = 8 ∧ ∃ i < 25, a = offset (stack s) (8 * i)
def readAt (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ∃ i < 13, a = offset (stack s) (8 * i)) ∨
  (n = 8 ∧ ∃ i < 4, a = offset (key s) (8 * i) ∨ a = offset (entropy s) (8 * i))

def scope (p : Placement) (base : Address) (s t : RAMMachine) : Native.Scope :=
  let writable := fun a => Native.inside a (stack s-480) 480 ∨ Native.inside a (key s) 32
  ⟨p,t,fun a => (Native.inside a (block s) 88 ∨
    Native.inside a (shaPC base) Crypto.RISCV64.image.size) ∨ writable a,
    writable,shaPC base,fun i => ¬inner p s i⟩

structure Lease (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) : Prop where
  environment : Native.Platform (scope p base s t)
  reads : ∀ f a, (scope p base s t).read a → (Arm64.Memory.ofFn f perm).canRead a 1 = true
  stores : ∀ f a, (scope p base s t).write a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true
  imageRead : ∀ f, (Arm64.Memory.ofFn f perm).canRead (shaPC base) Crypto.RISCV64.image.size = true
  textExecute : ∀ f, (Arm64.Memory.ofFn f perm).canExec (shaPC base) Crypto.RISCV64.codeEnd = true
  imageReadOnly : ∀ f, ∀ i < Crypto.RISCV64.image.size,
    let r := (Arm64.Memory.ofFn f perm).perm (offset (shaPC base) i)
    (r.w && !r.x) = false

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 132 ≤ 2^64
  loaded : ∀ i < 132, (view p s).byteAt (offset base i) = (Registered.image .linuxRV)[i]!.toBitVec
  code : ∀ i < 132, ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  bp : s.regs.get? .x25 = some (node s)
  arg : s.regs.get? .x10 = some (entropy s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 688 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  stateEnd : (node s).toNat + 256 ≤ 2^64
  keyEnd : (key s).toNat + 32 ≤ 2^64
  keyAligned : (key s).toNat % 8 = 0
  entropyEnd : (entropy s).toNat + 32 ≤ 2^64
  entropyAligned : (entropy s).toNat % 8 = 0
  outerSep : ∀ i < 208, ¬inner p s (p.physical (offset (stack s) i)).toNat
  keySep : ∀ i < 32, ¬outer p s (p.physical (offset (key s) i)).toNat
  entropySep : ∀ i < 32, ¬writes p s (p.physical (offset (entropy s) i)).toNat
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 132 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  shaAlign : (shaPC base).toNat % 8 = 0
  shaEnd : (shaPC base).toNat + Crypto.RISCV64.image.size ≤ 2^64
  shaLoaded : ∀ i < Crypto.RISCV64.image.size,
    (view p s).byteAt (offset (shaPC base) i) = Crypto.RISCV64.image[i]!.toBitVec
  shaSep : ∀ i < Crypto.RISCV64.image.size, ¬writes p s (p.physical (offset (shaPC base) i)).toNat
  digestSep : ∀ i < 32, ¬owns p (stack s - 480) 480 (p.physical (offset (key s) i)).toNat
  lease : ∀ t, Frame s t (outer p s) → Lease p base s t perm

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ node s = node t ∧ link s = link t ∧ entropy s = entropy t

end Quic.Reseed.RISCV64
