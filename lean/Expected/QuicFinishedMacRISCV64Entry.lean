import Expected.QuicFinishedMacMemory
import Expected.QuicExpandLabelRISCV64Outcome
import Expected.QuicFinishedMacRISCV64Program
import Expected.QuicHkdfExtractRISCV64Trace
import Expected.QuicTlsHashRISCV64Registered
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.HMACSHA256 (Routine)

def offset (a : Address) (i : Nat) := a + BitVec.ofNat 64 i
def outer (p : Placement) (s : RAMMachine) := owns p (stackPointer s - 400) 400
def snapshot (s : RAMMachine) (i : Nat) := (savedGpr s i).getD 0

def hmacPC (base : Address) := base + 48368
def shaPC (base : Address) := hmacPC base + BitVec.ofInt 64 Crypto.HMACSHA256.RISCV64.sha256Offset
def routinePC (base : Address) (r : Routine) := hmacPC base + BitVec.ofInt 64 r.offset
def bodies : List Routine :=
  [Crypto.HMACSHA256.RISCV64.entry,Crypto.HMACSHA256.RISCV64.key,
   Crypto.HMACSHA256.RISCV64.finish,Crypto.HKDFSHA256.RISCV64.extract,Crypto.HKDFSHA256.RISCV64.expand]

def expandPC (base : Address) := base - 15328
def hashPC (base : Address) := base - 480
def copyPC (base : Address) := base - 17488
def tls (s : RAMMachine) := (s.regs.get? .x18).getD 0
def secret (s : RAMMachine) := (s.regs.get? .x10).getD 0
def dst (s : RAMMachine) := (s.regs.get? .x11).getD 0
def count (p : Placement) (s : RAMMachine) := (mappedBytes (view p s) (tls s+704+16) 8).toNat
def bottom (s : RAMMachine) := stackPointer s - 1920
def macLow (s : RAMMachine) := stackPointer s - 1312
def pointers (base : Address) (s : RAMMachine) : Args :=
  ⟨tls s,secret s,base+14647,dst s,offset (bottom s) 1656,offset (bottom s) 1712⟩
def stack (s : RAMMachine) := stackPointer s - 400
def writes (p : Placement) (s : RAMMachine) (i : Nat) :=
  owns p (bottom s) 1920 i ∨ owns p (dst s) 32 i ∨ owns p (tls s+616) 32 i

def rangeAt (start : Address) (size : Nat) (a : Address) (n : Nat) :=
  (n = 1 ∨ n = 8) ∧ ∃ i, i+n ≤ size ∧ a = offset start i ∧ a.toNat % n = 0

def writeAt (_p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  rangeAt (stack s) 400 a n

def readAt (p : Placement) (s : RAMMachine) (a : Address) (n : Nat) :=
  writeAt p s a n

def scope (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) : Native.Scope :=
  let rights := (Arm64.Memory.ofFn (fun _ => 0) perm).perm
  ⟨p,t,fun a => (rights a).r = true,
    fun a => ((rights a).w && !(rights a).x) = true,shaPC base,fun i => ¬writes p s i⟩

structure Lease (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) : Prop where
  environment : Native.Platform (scope p base s t perm)
  fetch : ∀ m, (scope p base s t perm).live m → ∀ r ∈ bodies,
    ∀ i n : Nat, (n = 2 ∨ n = 4) → i+n ≤ r.image.size + 2 →
    (offset (routinePC base r) i).toNat % n = 0 →
    OrdinaryRead (view p m) m (offset (routinePC base r) i) n (.InstructionFetch ())

structure Entry (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  pc : s.regs.get? .PC = some base
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 224 ≤ 2^64
  before : 17488 ≤ base.toNat
  loaded : ∀ i, i < 224 → (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i, i < 224 → ¬ writes p s (p.physical (offset base i)).toNat
  initialized : Native.Initialized s
  sp : s.regs.get? .x2 = some (stackPointer s)
  secretAt : s.regs.get? .x10 = some (secret s)
  dstAt : s.regs.get? .x11 = some (dst s)
  tlsAt : s.regs.get? .x18 = some (tls s)
  spAligned : (stackPointer s).toNat % 16 = 0
  lower : 1920 ≤ (stackPointer s).toNat
  ret : (link s).toNat % 2 = 0
  buffers : Buffers (bottom s) 1920 (pointers base s)
  literal : Quic.ExpandLabel.collect (view p s).byteAt (base+14647) 8 = label
  length : count p s ≤ 7440
  tlsAligned : (tls s).toNat % 8 = 0
  dstAligned : (dst s).toNat % 8 = 0
  unique : ∀ a b, writes p s (p.physical a).toNat → p.physical a = p.physical b → a = b
  contiguous : ∀ a n, writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 224 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt p s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt p s a n → StoreGrant t a (p.physical a) n
  shaAlign : (shaPC base).toNat % 8 = 0
  shaEnd : (shaPC base).toNat + Crypto.RISCV64.image.size ≤ 2^64
  shaLoaded : ∀ i < Crypto.RISCV64.image.size,
    (view p s).byteAt (offset (shaPC base) i) = Crypto.RISCV64.image[i]!.toBitVec
  shaSep : ∀ i < Crypto.RISCV64.image.size, ¬writes p s (p.physical (offset (shaPC base) i)).toNat
  routines : ∀ r ∈ bodies, let a := routinePC base r
    a.toNat % 2 = 0 ∧ a.toNat + r.image.size + 2 ≤ 2^64 ∧
      (∀ i < r.image.size, (view p s).byteAt (offset a i) = r.image[i]!.toBitVec ∧
        ¬writes p s (p.physical (offset a i)).toNat) ∧
      ∀ f, (Arm64.Memory.ofFn f perm).canExec a r.image.size = true
  lease : ∀ t, Frame s t (writes p s) → Lease p base s t perm
  stackRead : ∀ f a, within (macLow s) 1296 a → (Arm64.Memory.ofFn f perm).canRead a 1 = true
  stackWrite : ∀ f a, within (macLow s) 1296 a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true
  outputWrite : ∀ f a, within (dst s) 32 a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true
  imageRead : ∀ f, (Arm64.Memory.ofFn f perm).canRead (shaPC base) Crypto.RISCV64.image.size = true
  textExecute : ∀ f, (Arm64.Memory.ofFn f perm).canExec (shaPC base) Crypto.RISCV64.codeEnd = true
  imageReadOnly : ∀ f, ∀ i < Crypto.RISCV64.image.size,
    let r := (Arm64.Memory.ofFn f perm).perm (offset (shaPC base) i)
    (r.w && !r.x) = false

inductive Path (base : Address) : RAMMachine → List Event → RAMMachine → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {s t u : RAMMachine} {tail}
      (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (offset base off))
      (step : retire.run s = .ok true t) (rest : Path base t tail u) :
      Path base s (observe (offset base off) off s :: tail) u

def Public (p : Placement) (s t : RAMMachine) :=
  stackPointer s = stackPointer t ∧ secret s = secret t ∧ dst s = dst t ∧ tls s = tls t ∧
  link s = link t ∧ count p s = count p t

end Quic.FinishedMac.RISCV64
