import Expected.QuicAppKeysRISCV64Outcome
import Expected.QuicHandshakeKeysRISCV64Entry
noncomputable section

namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered
open Crypto.HMACSHA256 (Routine)

structure Resources (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  extent : base.toNat + 302 ≤ 2^64
  before : 17088 ≤ base.toNat
  loaded : ∀ i, validBytes i 1 → (view p s).byteAt (offset base i) = codeByte i
  code : ∀ i, validBytes i 1 → ¬ writes p s (p.physical (offset base i)).toNat
  unique : ∀ a b, writes p s (p.physical a).toNat → p.physical a = p.physical b → a = b
  contiguous : ∀ a n, writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → validBytes i n →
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
  stackRead : ∀ f a, within (bottom s) 1296 a → (Arm64.Memory.ofFn f perm).canRead a 1 = true
  stackWrite : ∀ f a, within (bottom s) 1296 a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true
  outputWrite : ∀ f a, within (pointers s).dst 32 a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true
  imageRead : ∀ f, (Arm64.Memory.ofFn f perm).canRead (shaPC base) Crypto.RISCV64.image.size = true
  textExecute : ∀ f, (Arm64.Memory.ofFn f perm).canExec (shaPC base) Crypto.RISCV64.codeEnd = true
  imageReadOnly : ∀ f, ∀ i < Crypto.RISCV64.image.size,
    let r := (Arm64.Memory.ofFn f perm).perm (offset (shaPC base) i)
    (r.w && !r.x) = false

end Quic.HkdfExtract.RISCV64

namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


def Available (p : Placement) (base : Address) (s t : RAMMachine) :=
  Frame s t (writes p s) ∧ stackPointer t = stack s ∧ conn t = conn s ∧ tls t = tls s ∧
    Outside (bottom s) 1856 (writable (pointers base s)) (view p s).byteAt (view p t).byteAt

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  secrets : ∀ t, Available p base s t → ∀ d, Quic.DeriveSecret.RISCV64.pointers t = derive (pointers base s) d →
    Quic.DeriveSecret.RISCV64.Environment p (secretPC base) t perm ∧
    Quic.DeriveSecret.RISCV64.Grants p (secretPC base) t perm
  install : ∀ t, Available p base s t →
    Quic.InstallKeys.RISCV64.pointers (installPC base) t = pair (pointers base s) →
    Quic.InstallKeys.RISCV64.Environment p (installPC base) t perm ∧
    Quic.InstallKeys.RISCV64.Grants p (installPC base) t perm
  extract : ∀ t, Available p base s t →
    (Quic.HkdfExtract.RISCV64.pointers t = initial (pointers base s) ∨
      Quic.HkdfExtract.RISCV64.pointers t = finalArgs (pointers base s)) →
    Quic.HkdfExtract.RISCV64.Resources p (extractPC base) t perm
  expand : ∀ t, Available p base s t → Quic.ExpandLabel.RISCV64.pointers t = expandArgs (pointers base s) →
    Quic.ExpandLabel.RISCV64.Resources p (expandPC base) t perm

structure Trace where
  initial : List Event
  start : Quic.HkdfExtract.RISCV64.Trace
  prepare : List Event
  client : Quic.DeriveSecret.RISCV64.Trace
  middle : List Event
  server : Quic.DeriveSecret.RISCV64.Trace
  setup : List Event
  keys : Quic.InstallKeys.RISCV64.Trace
  last : List Event
  expand : Quic.ExpandLabel.RISCV64.Trace
  done : List Event
  master : Quic.HkdfExtract.RISCV64.Trace
  final : List Event

def Secret (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.DeriveSecret.RISCV64.Trace) :=
  (Quic.DeriveSecret.RISCV64.Entry p (secretPC base) s perm ∧ Quic.DeriveSecret.RISCV64.Grants p (secretPC base) s perm) ∧
    Quic.DeriveSecret.RISCV64.RunTo p (secretPC base) s t perm log

def Install (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.InstallKeys.RISCV64.Trace) :=
  (Quic.InstallKeys.RISCV64.Entry p (installPC base) s perm ∧ Quic.InstallKeys.RISCV64.Grants p (installPC base) s perm) ∧
    Quic.InstallKeys.RISCV64.RunTo p (installPC base) s t perm log

def Extract (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.HkdfExtract.RISCV64.Trace) :=
  Quic.HkdfExtract.RISCV64.Entry p (extractPC base) s perm ∧
    Quic.HkdfExtract.RISCV64.RunTo p (extractPC base) s t perm log

def Expand (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.ExpandLabel.RISCV64.Trace) :=
  Quic.ExpandLabel.RISCV64.Entry p (expandPC base) s perm ∧
    Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) s t perm log

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) : Prop :=
  ∃ i j a b c d e f g h k l out, Path base s log.initial i ∧ log.initial.length = 19 ∧
    Extract p base i j perm log.start ∧ Path base j log.prepare a ∧ log.prepare.length = 6 ∧
    Secret p base a b perm log.client ∧ Path base b log.middle c ∧ log.middle.length = 6 ∧
    Secret p base c d perm log.server ∧ Path base d log.setup e ∧ log.setup.length = 4 ∧
    Install p base e f perm log.keys ∧ Path base f log.last g ∧ log.last.length = 10 ∧
    Expand p base g h perm log.expand ∧ Path base h log.done k ∧ log.done.length = 4 ∧
    Extract p base k l perm log.master ∧ Path base l log.final out ∧ log.final.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some 0 ∧
    Post (bottom s) 1856 (pointers base s) (count p s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.HandshakeKeys.RISCV64
