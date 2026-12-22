import Expected.QuicMaybeKeyUpdateARM64TimerOps

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline
open Quic.ExpandLabel.ARM64 (OS)
open Quic.HeapFree.Registered (Event)

inductive Trace where
  | skip (path : List Event)
  | active (front : List Event) (rotation : Quic.KeyUpdate.ARM64.Trace)
      (middle : List Event) (timer : List Quic.PhaseStart.ARM64.Event) (tail : List Event)

def Result (base : Address) (s out : State) :=
  out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
  (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
  Post (bottom s) 1920 (pointers base s) (reg s 27) s.mem.read8 out.mem.read8

def Run (os : OS) (base : Address) (s : State) : Trace → Prop
  | .skip log => ¬due (control s) ∧ log.length ≤ 39 ∧
      ∃ out, Path base s log out ∧ Result base s out
  | .active front rotation middle timer tail =>
      due (control s) ∧ front.length ≤ 33 ∧ middle.length = 3 ∧ tail.length = 7 ∧
      ∃ t u v w out, Path base s front t ∧
        Quic.KeyUpdate.ARM64.RunTo os (updatePC base) t u rotation ∧
        Path base u middle v ∧ Quic.PhaseStart.ARM64.Runs (timerPC base) v w timer ∧
        Path base w tail out ∧ reg out 0 = 0 ∧ Result base s out

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t → Public s t →
    ∃ log, Run os base s log ∧ Run os base t log

end Quic.MaybeKeyUpdate.ARM64
