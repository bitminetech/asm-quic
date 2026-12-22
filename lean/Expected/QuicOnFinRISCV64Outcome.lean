import Expected.QuicOnFinRISCV64Exit
import Expected.QuicOnFinRISCV64Supply
import Expected.QuicFinMessageRISCV64Outcome

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.FinishedMac (Outside)


inductive Trace where
  | reject (events : List Event)
  | verify (initial : List Event) (mac : Quic.FinishedMac.RISCV64.Trace)
      (middle : List Event) (comparison : List Quic.Equal.Registered.Event) (final : List Event)

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Trace → Prop
  | .reject events =>
    Quic.OnFin.length (pointers base s) ≠ 32 ∧ events.length = 34 ∧
    ∃ out, Path base s events out ∧ Exit p base s out
  | .verify initial mac middle comparison final =>
    Quic.OnFin.length (pointers base s) = 32 ∧
    ∃ a b c d out footprint, Path base s initial a ∧ initial.length = 25 ∧
      Quic.FinishedMac.RISCV64.Entry p (macPC base) a perm ∧
      Quic.FinishedMac.RISCV64.RunTo p (macPC base) a b perm mac ∧
      Path base b middle c ∧ middle.length = 207 ∧
      Quic.Equal.RISCV64.Entry (compareKey base s) (view p c) p.physical footprint c ∧
      Quic.Equal.RISCV64.Executes c comparison d ∧ comparison.length = 298 ∧
      Path base d final out ∧ final.length = 27 ∧ Exit p base s out

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.OnFin.RISCV64
