import Expected.QuicDeriveKeysRISCV64Outcome
import Expected.QuicInstallKeysRISCV64Entry
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Part} {done : List UInt8}


structure Resources (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  extent : base.toNat + 144 ≤ 2^64
  loaded : ∀ i < 144, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 144, ¬ writes p s (p.physical (offset base i)).toNat
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 144 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  expandAlign : (expandPC base).toNat % 4 = 0
  expandSep : ∀ i < 112, ¬extra p s (p.physical (offset (stack s) i)).toNat
  stackAlias : ∀ a, ¬Quic.HkdfExtract.within (bottom s) 1632 a → ¬outer p s (p.physical a).toNat


def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d e f, Path base s log.initial a ∧ log.initial.length = 25 ∧
    Call p base a b perm log.key ∧ Path base b log.middle c ∧ log.middle.length = 9 ∧
    Call p base c d perm log.iv ∧ Path base d log.last e ∧ log.last.length = 10 ∧
    Call p base e f perm log.hp ∧ Path base f log.final out ∧ log.final.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (dstPtr s+48) ∧
    Post (bottom s) 1632 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

end Quic.DeriveKeys.RISCV64

namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


def Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) :=
  ∀ (k : Direction) t, Frame s t (writes p s) → stackPointer t = stack s →
    Quic.DeriveKeys.RISCV64.pointers (childPC base) t = args (pointers base s) (view p s).byteAt k →
    Quic.DeriveKeys.RISCV64.Resources p (childPC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) t perm

structure Trace where
  initial : List Event
  rx : Quic.DeriveKeys.RISCV64.Trace
  middle : List Event
  tx : Quic.DeriveKeys.RISCV64.Trace
  final : List Event

def Call (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.DeriveKeys.RISCV64.Trace) :=
  (Quic.DeriveKeys.RISCV64.Entry p (childPC base) s perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) s perm) ∧
  Quic.DeriveKeys.RISCV64.RunTo p (childPC base) s t perm log

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d out, Path base s log.initial a ∧ log.initial.length ≤ 27 ∧
    Call p base a b perm log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call p base c d perm log.tx ∧ Path base d log.final out ∧ log.final.length = 18 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (flagsAt s+368) ∧
    Post (bottom s) 1744 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.InstallKeys.RISCV64
