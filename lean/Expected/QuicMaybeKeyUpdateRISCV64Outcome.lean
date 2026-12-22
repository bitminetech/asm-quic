import Expected.QuicMaybeKeyUpdateRISCV64Resources

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.KeyUpdate (Args role writable)
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false


inductive Trace where
  | skip (path : List Event)
  | active (front : List Event) (rotation : Quic.KeyUpdate.RISCV64.Trace)
      (middle : List Event) (timer : List Quic.PTOPeriodUncapped.Event) (tail : List Event)

def Result (p : Placement) (base : Address) (s out : RAMMachine) :=
  out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr out i = savedGpr s i) ∧ AccessFrame s out (writes p s) ∧
  Post (bottom s) 2096 (pointers base s) (statePtr s) (view p s).byteAt (view p out).byteAt

def Run (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Trace → Prop
  | .skip log => ¬due (control p s) ∧ log.length ≤ 49 ∧
      ∃ out, Path base s log out ∧ Result p base s out
  | .active front rotation middle clocks tail =>
      due (control p s) ∧ front.length ≤ 35 ∧ middle.length = 3 ∧ tail.length = 15 ∧
      ∃ t u v w out, Path base s front t ∧
        Quic.KeyUpdate.RISCV64.RunTo p (updatePC base) t u perm rotation ∧
        Path base u middle v ∧ Quic.PhaseStart.RISCV64.Runs (placement p) (timer base s v) w clocks ∧
        Path base w tail out ∧ out.regs.get? .x10 = some 0 ∧ Result p base s out

def EqualAt (base : Address) : Prop :=
  ∀ p s t ra rb, Entry p base s ra ∧ Grants p base s ra →
    Entry p base t rb ∧ Grants p base t rb → Public p s t →
    ∃ log, Run p base s ra log ∧ Run p base t rb log

end Quic.MaybeKeyUpdate.RISCV64
