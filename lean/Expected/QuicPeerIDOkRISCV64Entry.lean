import Expected.QuicPeerIDOkMemory
import Expected.QuicTlsHashRISCV64Registered
import Expected.QuicPeerIDOkRISCV64Program

noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

def shaPC (base : Address) := base + 234 + 55078
def tls (s : RAMMachine) := (s.regs.get? .x18).getD 0
def host (s : RAMMachine) := tls s + 320
def expected (s : RAMMachine) := tls s + 656
def size (p : Placement) (s : RAMMachine) := (mappedBytes (view p s) (tls s+312) 8).toNat
def idExtent (p : Placement) (s : RAMMachine) := (mappedBytes (view p s) (tls s+648) 8).toNat
def stack (s : RAMMachine) := stackPointer s - 368
def buf (s : RAMMachine) := stack s + 112
def digestPtr (s : RAMMachine) := stack s + 272
def inner (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (stack s-480) 480 i ∨ owns p (digestPtr s) 32 i
def outer (p : Placement) (s : RAMMachine) (i : Nat) := owns p (stack s) 368 i
def writes (p : Placement) (s : RAMMachine) (i : Nat) := outer p s i ∨ inner p s i

def writeAt (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ∃ i < 46, a = offset (stack s) (8 * i)) ∨
  (n = 1 ∧ ∃ i < 368, a = offset (stack s) i)
def readAt (s : RAMMachine) (a : Address) (n : Nat) :=
  (n = 8 ∧ ∃ i < 46, a = offset (stack s) (8 * i)) ∨
  (n = 1 ∧ ∃ i < 368, a = offset (stack s) i) ∨
  ((n = 1 ∨ n = 8) ∧ ∃ i, i+n ≤ 704 ∧ a = offset (tls s) i ∧ a.toNat % n = 0)

def scope (p : Placement) (base : Address) (s t : RAMMachine) : Native.Scope :=
  let writable := fun a => Native.inside a (stack s-480) 480 ∨ Native.inside a (digestPtr s) 32
  ⟨p,t,fun a => (Native.inside a (buf s) 152 ∨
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
  extent : base.toNat + 304 ≤ 2^64
  before : 9200 ≤ base.toNat
  loaded : ∀ i, validBytes i 1 → (view p s).byteAt (offset base i) = codeByte i
  code : ∀ i, validBytes i 1 → ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  bp : s.regs.get? .x18 = some (tls s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 848 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  tlsEnd : (tls s).toNat + 704 ≤ 2^64
  tlsAligned : (tls s).toNat % 8 = 0
  hostBound : size p s ≤ 128
  idBound : idExtent p s ≤ 48
  outerSep : ∀ i < 368, (i < 272 ∨ 304 ≤ i) →
    ¬inner p s (p.physical (offset (stack s) i)).toNat
  tlsSep : ∀ i < 704, ¬writes p s (p.physical (offset (tls s) i)).toNat
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → validBytes i n →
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
  digestSep : ∀ i < 32, ¬owns p (stack s - 480) 480 (p.physical (offset (digestPtr s) i)).toNat
  lease : ∀ t, Frame s t (writes p s) → Lease p base s t perm

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ sites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ tls s = tls t ∧ link s = link t ∧
  size p s = size p t ∧ idExtent p s = idExtent p t

end Quic.PeerIDOk.RISCV64
