import Expected.QuicMessageHashMemory
import Expected.QuicTlsHashRISCV64Registered
import Expected.QuicMessageHashRISCV64Program

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

def hashPC (base : Address) := base + 30 + (-7870)
def shaPC (base : Address) := target .current (hashPC base)
def tls (s : RAMMachine) := (s.regs.get? .x18).getD 0
def stack (s : RAMMachine) := stackPointer s - 128
def count (p : Placement) (s : RAMMachine) := (mappedBytes (view p s) (tls s+704+16) 8).toNat

def inner (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (stack s-112) 112 i ∨ owns p (stack s-592) 480 i ∨ owns p (tls s+616) 32 i

def outer (p : Placement) (s : RAMMachine) (i : Nat) := owns p (stack s) 128 i
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  outer p s i ∨ inner p s i ∨ owns p (tls s+720) 44 i

def writeAt (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ((∃ i < 16, a = offset (stack s) (8 * i)) ∨ a = tls s+720)) ∨
  (n = 1 ∧ region (tls s) 728 36 a)

def readAt (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ∃ i < 16, a = offset (stack s) (8 * i)) ∨
  (n = 1 ∧ region (tls s) 616 32 a)

/-- Ordinary Linux RAM grants for the inner wrapper and SHA execution.
No instruction outcome or register value is assumed here. -/
structure Lease (p : Placement) (base : Address) (t : RAMMachine) (perm : Native.Rights) : Prop where
  boundary : Boundary p t .current (hashPC base)
  environment : Native.Platform (Native.scope p (hashPC base) t)
  reads : ∀ f a, (Native.scope p (hashPC base) t).read a → (Arm64.Memory.ofFn f perm).canRead a 1 = true
  stores : ∀ f a, (Native.scope p (hashPC base) t).write a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true
  imageRead : ∀ f, (Arm64.Memory.ofFn f perm).canRead (shaPC base) Crypto.RISCV64.image.size = true
  textExecute : ∀ f, (Arm64.Memory.ofFn f perm).canExec (shaPC base) Crypto.RISCV64.codeEnd = true
  imageReadOnly : ∀ f, ∀ i < Crypto.RISCV64.image.size,
    let r := (Arm64.Memory.ofFn f perm).perm (offset (shaPC base) i)
    (r.w && !r.x) = false

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 180 ≤ 2^64
  loaded : ∀ i < 180, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 180, ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  bp : s.regs.get? .x18 = some (tls s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 720 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  layout : TlsLayout p s (tls s+704) (tls s+616)
  tlsEnd : (tls s).toNat + 8168 ≤ 2^64
  outerSep : ∀ i < 128, ¬inner p s (p.physical (offset (stack s) i)).toNat
  tlsSep : ∀ i < 8168, ¬outer p s (p.physical (offset (tls s) i)).toNat
  innerSep : ∀ i < 8168, ¬region (tls s) 616 32 (offset (tls s) i) →
    ¬inner p s (p.physical (offset (tls s) i)).toNat
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 180 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  hashAlign : (hashPC base).toNat % 4 = 0
  hashEnd : (hashPC base).toNat + 36 + (jalOffset .current).toNat < 2^64
  hashLoaded : ∀ i < (Quic.TlsHash.RISCV64.image .current).length,
    (view p s).byteAt (offset (hashPC base) i) = (Quic.TlsHash.RISCV64.image .current)[i]!.toBitVec
  hashSep : ∀ i < (Quic.TlsHash.RISCV64.image .current).length,
    ¬writes p s (p.physical (offset (hashPC base) i)).toNat
  shaAlign : (shaPC base).toNat % 8 = 0
  shaEnd : (shaPC base).toNat + Crypto.RISCV64.image.size ≤ 2^64
  shaLoaded : ∀ i < Crypto.RISCV64.image.size,
    (view p s).byteAt (offset (shaPC base) i) = Crypto.RISCV64.image[i]!.toBitVec
  shaSep : ∀ i < Crypto.RISCV64.image.size, ¬writes p s (p.physical (offset (shaPC base) i)).toNat
  savedSep : ∀ i < 112, let index := (p.physical (offset (stack s - 112) i)).toNat
    ¬ owns p (stack s - 592) 480 index ∧ ¬ owns p (tls s + 616) 32 index
  digestSep : ∀ i < 32,
    ¬owns p (stack s - 592) 480 (p.physical (offset (tls s+616) i)).toNat
  shaStack : ∀ i < 480, p.readable (offset (stack s-592) i) ∧ p.writable (offset (stack s-592) i)
  lease : ∀ t, Frame s t (outer p s) → stackPointer t = stack s → tlsPointer t = tls s →
    Lease p base t perm

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ tls s = tls t ∧ link s = link t ∧ count p s = count p t

end Quic.MessageHash.RISCV64
