import Expected.QuicHkdfExtractARM64Outer

namespace Quic.HkdfExtract.ARM64
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Crypto.ARM64.Imported (InstructionObservation)

def Exit (s t : State) : Prop :=
  t.sp = s.sp ∧ t.pc = reg s 30 ∧ t.status = .Running ∧ reg t 0 = 0 ∧
  (∀ r : Fin 11, reg t (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
  Post (bottom s) 1200 (pointers s) s.mem.read8 t.mem.read8

structure Trace where
  before : List Segment
  extract : List InstructionObservation
  after : List Event

def Executes (os : OS) (base : Address) (s : State) (trace : Trace) : Prop :=
  ∃ t u out, Outer (win os) base s trace.before t ∧
    Run (hmacPC (win os) base) t trace.extract u ∧
    Path (win os) base u trace.after out ∧ Exit s out ∧
    steps trace.before ≤ 185 ∧ trace.extract.length ≤ 21746 ∧ trace.after.length = 8

def EqualAt (os : OS) (base : Address) :=
  ∀ s t, Entry os base s → Entry os base t → Public s t →
    ∃ trace, Executes os base s trace ∧ Executes os base t trace

end Quic.HkdfExtract.ARM64
