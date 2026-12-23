import Expected.QuicInitialInstallRISCV64Grants
import Expected.QuicInitialInstallRISCV64CopyEntry
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)


structure Trace where
  pre : List Event
  nested : Quic.InitialDerive.RISCV64.Trace
  rx : List Event
  receive : List Quic.Copy.RISCV64.Event
  tx : List Event
  transmit : List Quic.Copy.RISCV64.Event
  tail : List Event

def Route (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d e f, Path base s log.pre a ∧ log.pre.length = 17 ∧
    (Quic.InitialDerive.RISCV64.Entry p (childPC base) a perm ∧
     Quic.InitialDerive.RISCV64.Grants p (childPC base) a perm) ∧
    Quic.InitialDerive.RISCV64.RunTo p (childPC base) a b perm log.nested ∧
    Path base b log.rx c ∧ log.rx.length ≤ 17 ∧
    Quic.Copy.RISCV64.ObservedReplay c log.receive d ∧ log.receive.length ≤ 345 ∧
    Path base d log.tx e ∧ log.tx.length ≤ 16 ∧
    Quic.Copy.RISCV64.ObservedReplay e log.transmit f ∧ log.transmit.length ≤ 345 ∧
    Path base f log.tail out ∧ log.tail.length = 20

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (trace : Trace) :=
  ∃ out, Route p base s out perm trace ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧ Frame s out (writes p s) ∧
    ∃ value, out.regs.get? .x10 = some value ∧
    Post (bottom s) 2272 (pointers base s) (count p s) (view p s).byteAt (view p out).byteAt

def EqualAt (p : Placement) (base : Address) : Prop :=
  ∀ s t l r, Entry p base s l ∧ Grants p base s l ∧ CopyResources p base s →
    Entry p base t r ∧ Grants p base t r ∧ CopyResources p base t → Public p s t →
    ∃ trace, Run p base s l trace ∧ Run p base t r trace

end Quic.InitialInstall.RISCV64
