import Expected.QuicExpandLabelARM64Outer

namespace Quic.ExpandLabel.ARM64
open Arm64 Quic.Baseline
open Quic.HkdfExtract (atByte)
open Quic.HkdfExtract.ARM64 (Run)
open Crypto.ARM64.Imported (InstructionObservation)

def Exit (s t : State) : Prop :=
  t.sp = s.sp ∧ t.pc = reg s 30 ∧ t.status = .Running ∧
  reg t 0 = atByte (reg s 6) (reg s 5).toNat ∧
  (∀ r : Fin 11, reg t (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
  Post (bottom s) 1408 (pointers s) s.mem.read8 t.mem.read8

structure Trace where
  before : List Segment
  expand : List InstructionObservation
  after : List Segment

def Executes (os : OS) (base : Address) (s : State) (trace : Trace) : Prop :=
  ∃ t u out, Outer (win os) base s trace.before t ∧
    Run (hmacPC (win os) base) t trace.expand u ∧
    Outer (win os) base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 263 ∧ trace.expand.length ≤ 48294 ∧ steps trace.after ≤ 110

def EqualAt (os : OS) (base : Address) :=
  ∀ s t, Entry os base s → Entry os base t → Public s t →
    ∃ trace, Executes os base s trace ∧ Executes os base t trace

end Quic.ExpandLabel.ARM64
