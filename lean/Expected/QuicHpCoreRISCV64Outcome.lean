import Expected.QuicHpCoreRISCV64Grants
import Expected.QuicHpCoreOutcome

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)

structure Trace where
  pre : List Event
  aes : List (List Crypto.RISCV64.Access)
  tail : List Event

def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  (∃ t u, Path base s log.pre t ∧ log.pre.length = 33 ∧
    Linux.Run t log.aes u ∧ log.aes.length ≤ aesLimit ∧
    (∀ row ∈ log.aes, ∀ a ∈ row, Native.GrantAt (scope p base s t perm) a) ∧
    Path base u log.tail out ∧ log.tail.length = 20) ∧
  out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr out i = savedGpr s i) ∧ out.regs.get? .x10 = some 0 ∧
  Frame s out (writes p s) ∧ Post (bottom s) 1696 (pointers s) (view p s).byteAt (view p out).byteAt

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ out, RunTo p base s out perm log

def EqualAt (p : Placement) (base : Address) :=
  ∀ s t l r, Entry p base s l ∧ Grants p base s l →
    Entry p base t r ∧ Grants p base t r → Public s t →
    ∃ trace, Run p base s l trace ∧ Run p base t r trace

end Quic.HpCore.RISCV64
