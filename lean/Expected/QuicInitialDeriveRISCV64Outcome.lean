import Expected.QuicInitialDeriveRISCV64Front
import Expected.QuicHandshakeKeysRISCV64Outcome
import Expected.QuicInstallKeysRISCV64Outcome
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)


def Available (p : Placement) (s t : RAMMachine) :=
  Frame s t (writes p s) ∧ stackPointer t = stack s ∧
    ∀ a, ¬within (bottom s) 2048 a → ¬within (dst s) 96 a → (view p t).byteAt a = (view p s).byteAt a

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  copy : CopyResources p base s
  expand : ∀ t, Available p s t → ∀ d,
    Quic.ExpandLabel.RISCV64.pointers t = InitialDerive.expand (pointers base s) (offset (stack s) 208) (offset (stack s) 240) d →
    Quic.ExpandLabel.RISCV64.Resources p (expandPC base) t perm
  derive : ∀ t, Available p s t → ∀ d,
    Quic.DeriveKeys.RISCV64.pointers (derivePC base) t = InitialDerive.derive (pointers base s) (offset (stack s) 240) d →
    Quic.DeriveKeys.RISCV64.Resources p (derivePC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (derivePC base) t perm

def Update (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.ExpandLabel.RISCV64.Trace) :=
  Quic.ExpandLabel.RISCV64.Entry p (expandPC base) s perm ∧
  Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) s t perm log

def Call (p : Placement) (base : Address) (s t : RAMMachine) (perm : Native.Rights)
    (log : Quic.DeriveKeys.RISCV64.Trace) :=
  (Quic.DeriveKeys.RISCV64.Entry p (derivePC base) s perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (derivePC base) s perm) ∧
  Quic.DeriveKeys.RISCV64.RunTo p (derivePC base) s t perm log

structure SideLog where
  setup : List Event
  expand : Quic.ExpandLabel.RISCV64.Trace
  prepare : List Event
  derive : Quic.DeriveKeys.RISCV64.Trace

def SideRun (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : SideLog) :=
  ∃ a b c, Path base s log.setup a ∧ log.setup.length = 9 ∧
    Update p base a b perm log.expand ∧
    Path base b log.prepare c ∧ log.prepare.length = 3 ∧ Call p base c out perm log.derive

structure Trace where
  front : Front
  client : SideLog
  server : SideLog
  restore : List Event

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c out, Start p base s perm log.front a ∧
    SideRun p base a b perm log.client ∧ SideRun p base b c perm log.server ∧
    Path base c log.restore out ∧ log.restore.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧ out.regs.get? .x10 = some (dst s+96) ∧
    Frame s out (writes p s) ∧
    Post (bottom s) 2048 (pointers base s) (count p s) (view p s).byteAt (view p out).byteAt

def EqualAt (p : Placement) (base : Address) : Prop :=
  ∀ s t l r, Entry p base s l ∧ Grants p base s l →
    Entry p base t r ∧ Grants p base t r → Public p s t →
    ∃ trace, Run p base s l trace ∧ Run p base t r trace

end Quic.InitialDerive.RISCV64
