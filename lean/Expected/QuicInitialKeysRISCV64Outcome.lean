import Expected.QuicInitialKeysRISCV64Entry
import Expected.QuicInitialKeysRISCV64Child
import Expected.QuicInitialKeysMemory
noncomputable section
namespace Quic.InitialKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)


def Available (p : Placement) (s t : RAMMachine) :=
  Frame s t (writes p s) ∧ stackPointer t = stack s ∧
  Quic.InitialDerive.RISCV64.dst t = dst s ∧ Quic.InitialDerive.RISCV64.cid t = cid s ∧
  ∀ a, ¬within (stack s) 112 a → (view p t).byteAt a = (view p s).byteAt a

namespace Child
open Quic.InitialDerive.RISCV64 (Lease bodies routinePC shaPC macLow)
structure Resources (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  extent : base.toNat + 344 ≤ 2^64
  before : 2960 ≤ base.toNat
  loaded : ∀ i, i < 344 → (view p s).byteAt (offset base i) = (Quic.InitialDerive.Registered.fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i, i < 344 → ¬ Quic.InitialDerive.RISCV64.writes p s (p.physical (offset base i)).toNat
  contiguous : ∀ a n, Quic.InitialDerive.RISCV64.writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (Quic.InitialDerive.RISCV64.writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (Quic.InitialDerive.RISCV64.writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 344 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (Quic.InitialDerive.RISCV64.writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (Quic.InitialDerive.RISCV64.writes p s) → ∀ a n, Quic.InitialDerive.RISCV64.readAt p s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (Quic.InitialDerive.RISCV64.writes p s) → ∀ a n, Quic.InitialDerive.RISCV64.writeAt p s a n → StoreGrant t a (p.physical a) n
  shaAlign : (shaPC base).toNat % 8 = 0
  shaEnd : (shaPC base).toNat + Crypto.RISCV64.image.size ≤ 2^64
  shaLoaded : ∀ i < Crypto.RISCV64.image.size,
    (view p s).byteAt (offset (shaPC base) i) = Crypto.RISCV64.image[i]!.toBitVec
  shaSep : ∀ i < Crypto.RISCV64.image.size, ¬Quic.InitialDerive.RISCV64.writes p s (p.physical (offset (shaPC base) i)).toNat
  routines : ∀ r ∈ bodies, let a := routinePC base r
    a.toNat % 2 = 0 ∧ a.toNat + r.image.size + 2 ≤ 2^64 ∧
      (∀ i < r.image.size, (view p s).byteAt (offset a i) = r.image[i]!.toBitVec ∧
        ¬Quic.InitialDerive.RISCV64.writes p s (p.physical (offset a i)).toNat) ∧
      ∀ f, (Arm64.Memory.ofFn f perm).canExec a r.image.size = true
  lease : ∀ t, Frame s t (Quic.InitialDerive.RISCV64.writes p s) → Lease p base s t perm
  stackRead : ∀ f a, within (macLow s) 1312 a → (Arm64.Memory.ofFn f perm).canRead a 1 = true
  stackWrite : ∀ f a, within (macLow s) 1312 a → (Arm64.Memory.ofFn f perm).canWrite a 1 = true

  imageRead : ∀ f, (Arm64.Memory.ofFn f perm).canRead (shaPC base) Crypto.RISCV64.image.size = true
  textExecute : ∀ f, (Arm64.Memory.ofFn f perm).canExec (shaPC base) Crypto.RISCV64.codeEnd = true
  imageReadOnly : ∀ f, ∀ i < Crypto.RISCV64.image.size,
    let r := (Arm64.Memory.ofFn f perm).perm (offset (shaPC base) i)
    (r.w && !r.x) = false

end Child

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  resources : ∀ t, Available p s t →
    Child.Resources p (childPC base) t perm ∧ Quic.InitialDerive.RISCV64.Grants p (childPC base) t perm

inductive Trace where
  | reject (path : List Event)
  | accept (before : List Event) (nested : Quic.InitialDerive.RISCV64.Trace) (after : List Event)

def Route (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) : Trace → Prop
  | .reject path => 20 < count p s ∧ Path base s path out ∧ path.length = 35
  | .accept pre nested tail =>
    count p s ≤ 20 ∧ ∃ a b, Path base s pre a ∧ pre.length = 23 ∧
      (Quic.InitialDerive.RISCV64.Entry p (childPC base) a perm ∧
       Quic.InitialDerive.RISCV64.Grants p (childPC base) a perm) ∧
      Quic.InitialDerive.RISCV64.RunTo p (childPC base) a b perm nested ∧
      Path base b tail out ∧ tail.length = 16

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (trace : Trace) :=
  ∃ out, Route p base s out perm trace ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧ Frame s out (writes p s) ∧
    ∃ value, out.regs.get? .x10 = some value ∧
    Post (bottom s) 2160 (pointers base s) (count p s) (view p s).byteAt (view p out).byteAt value

def EqualAt (p : Placement) (base : Address) : Prop :=
  ∀ s t l r, Entry p base s l ∧ Grants p base s l →
    Entry p base t r ∧ Grants p base t r → Public p s t →
    ∃ trace, Run p base s l trace ∧ Run p base t r trace

end Quic.InitialKeys.RISCV64
