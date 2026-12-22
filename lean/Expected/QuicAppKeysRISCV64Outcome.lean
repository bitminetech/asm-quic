import Expected.QuicAppKeysRISCV64Entry
noncomputable section

namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

structure Environment (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 98 ≤ 2^64
  loaded : ∀ i < 98, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 98, ¬ writes p s (p.physical (offset base i)).toNat
  layout : TlsLayout p s (tls s+704) (tls s+616)
  outerSep : ∀ i < 112, ¬inner p s (p.physical (offset (stack s) i)).toNat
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
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 98 →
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
  stackAlias : ∀ a, ¬Quic.HkdfExtract.within (bottom s) 1632 a → ¬Quic.HkdfExtract.within (tls s+616) 32 a →
    ¬outer p s (p.physical a).toNat ∧ ¬inner p s (p.physical a).toNat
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

end Quic.DeriveSecret.RISCV64

namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

structure Environment (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 120 ≤ 2^64
  loaded : ∀ i < 120, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 120, ¬ writes p s (p.physical (offset base i)).toNat
  roleAlign : (roleAt s).toNat % 8 = 0
  flagsAlign : (flagsAt s).toNat % 8 = 0
  padding : ∀ d : Direction, (Quic.HkdfExtract.atByte (flagsAt s) d.start+28).toNat % 4 = 0
  mul : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ (currentlyEnabled .Ext_Zmmul).run t = .ok true t
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 120 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  childAlign : (childPC base).toNat % 4 = 0
  expandSep : ∀ i < 112, ¬extra p s (p.physical (offset (stack s) i)).toNat
  stackAlias : ∀ a, ¬Quic.HkdfExtract.within (bottom s) 1744 a → ¬outer p s (p.physical a).toNat

end Quic.InstallKeys.RISCV64

namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

structure Environment (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  aligned : base.toNat % 4 = 0
  extent : base.toNat + 136 ≤ 2^64
  loaded : ∀ i < 136, (view p s).byteAt (offset base i) = (fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i < 136, ¬ writes p s (p.physical (offset base i)).toNat
  roleAlign : (roleAt s).toNat % 8 = 0
  hpAlign : ∀ i < 2, (offset (hpAt s) (8 * i)).toNat % 8 = 0
  outAlign : ∀ i < 2, (offset (dstAt s) (32+8 * i)).toNat % 8 = 0
  padding : (dstAt s+28).toNat % 4 = 0
  expandAlign : (expandPC base).toNat % 4 = 0
  unique : ∀ a b n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = p.physical b → offset a i = b
  contiguous : ∀ a n, writeAt s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 136 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (writes p s) → ∀ a n, readAt s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (writes p s) → ∀ a n, writeAt s a n → StoreGrant t a (p.physical a) n
  childAlign : (childPC base).toNat % 4 = 0
  expandSep : ∀ i < 112, ¬extra p s (p.physical (offset (stack s) i)).toNat
  tmpSep : ∀ i < 112, ¬owns p (tmp s) 32 (p.physical (offset (stack s) i)).toNat
  stackAlias : ∀ a, ¬Quic.HkdfExtract.within (bottom s) 1824 a → ¬outer p s (p.physical a).toNat

end Quic.NextRxKeys.RISCV64

namespace Quic.AppKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.AppKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


def Available (p : Placement) (base : Address) (s t : RAMMachine) :=
  Frame s t (writes p s) ∧ stackPointer t = stack s ∧ conn t = conn s ∧ tls t = tls s ∧
    Outside (bottom s) 1936 (writable (pointers base s)) (view p s).byteAt (view p t).byteAt

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  secrets : ∀ t, Available p base s t → ∀ d, Quic.DeriveSecret.RISCV64.pointers t = derive (pointers base s) d →
    Quic.DeriveSecret.RISCV64.Environment p (secretPC base) t perm ∧
    Quic.DeriveSecret.RISCV64.Grants p (secretPC base) t perm
  install : ∀ t, Available p base s t →
    Quic.InstallKeys.RISCV64.pointers (installPC base) t = pair (pointers base s) →
    Quic.InstallKeys.RISCV64.Environment p (installPC base) t perm ∧
    Quic.InstallKeys.RISCV64.Grants p (installPC base) t perm
  next : ∀ t, Available p base s t →
    Quic.NextRxKeys.RISCV64.pointers (nextPC base) t = updateArgs (pointers base s) →
    Quic.NextRxKeys.RISCV64.Environment p (nextPC base) t perm ∧
    Quic.NextRxKeys.RISCV64.Grants p (nextPC base) t perm

structure Trace where
  initial : List Event
  client : Quic.DeriveSecret.RISCV64.Trace
  middle : List Event
  server : Quic.DeriveSecret.RISCV64.Trace
  setup : List Event
  keys : Quic.InstallKeys.RISCV64.Trace
  last : List Event
  next : Quic.NextRxKeys.RISCV64.Trace
  final : List Event

def Secret (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.DeriveSecret.RISCV64.Trace) :=
  (Quic.DeriveSecret.RISCV64.Entry p (secretPC base) s perm ∧ Quic.DeriveSecret.RISCV64.Grants p (secretPC base) s perm) ∧
    Quic.DeriveSecret.RISCV64.RunTo p (secretPC base) s t perm log

def Install (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.InstallKeys.RISCV64.Trace) :=
  (Quic.InstallKeys.RISCV64.Entry p (installPC base) s perm ∧ Quic.InstallKeys.RISCV64.Grants p (installPC base) s perm) ∧
    Quic.InstallKeys.RISCV64.RunTo p (installPC base) s t perm log

def Next (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights) (log : Quic.NextRxKeys.RISCV64.Trace) :=
  (Quic.NextRxKeys.RISCV64.Entry p (nextPC base) s perm ∧ Quic.NextRxKeys.RISCV64.Grants p (nextPC base) s perm) ∧
    Quic.NextRxKeys.RISCV64.RunTo p (nextPC base) s t perm log

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) : Prop :=
  ∃ a b c d e f g h out, Path base s log.initial a ∧ log.initial.length = 20 ∧
    Secret p base a b perm log.client ∧ Path base b log.middle c ∧ log.middle.length = 6 ∧
    Secret p base c d perm log.server ∧ Path base d log.setup e ∧ log.setup.length = 4 ∧
    Install p base e f perm log.keys ∧ Path base f log.last g ∧ log.last.length = 1 ∧
    Next p base g h perm log.next ∧ Path base h log.final out ∧ log.final.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (conn s+1944) ∧
    Post (bottom s) 1936 (pointers base s) (count p s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.AppKeys.RISCV64
