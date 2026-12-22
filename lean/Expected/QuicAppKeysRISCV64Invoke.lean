import Expected.QuicDeriveSecretRISCV64Outcome
import Expected.QuicInstallKeysRISCV64Outcome
import Expected.QuicNextRxKeysRISCV64Outcome

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a t u v, Path base s log.initial a ∧ log.initial.length = 20 ∧
    Native.Entry p (hashPC base) a perm ∧ Native.countAt p a = count p s ∧
    Quic.MessageHash.RISCV64.RunTo p (hashPC base) a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.setup u ∧ log.setup.length = 8 ∧
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) u perm ∧
    Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) u v perm log.expand ∧
    Path base v log.final out ∧ log.final.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some ((pointers s).dst + 32) ∧
    Post (bottom s) 1632 (pointers s) (count p s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

end Quic.DeriveSecret.RISCV64

namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d, Path base s log.initial a ∧ log.initial.length ≤ 27 ∧
    Call p base a b perm log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call p base c d perm log.tx ∧ Path base d log.final out ∧ log.final.length = 18 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (flagsAt s+368) ∧
    Post (bottom s) 1744 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

end Quic.InstallKeys.RISCV64

namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c d, Path base s log.initial a ∧ log.initial.length ≤ 26 ∧
    Update p base a b perm log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call p base c d perm log.tx ∧ Path base d log.final out ∧ log.final.length = 21 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    out.regs.get? .x10 = some (dstAt s+48) ∧
    Post (bottom s) 1824 (pointers base s) (view p s).byteAt (view p out).byteAt ∧
    Frame s out (writes p s)

end Quic.NextRxKeys.RISCV64
