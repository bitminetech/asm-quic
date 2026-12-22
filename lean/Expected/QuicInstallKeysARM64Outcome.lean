import Expected.QuicDeriveKeysARM64Outcome
import Expected.QuicInstallKeysARM64Entry

namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (within atByte)
open Quic.ExpandLabel.ARM64 (OS)

def RunTo (os : OS) (base : Address) (s out : State) (log : Trace) : Prop :=
  ∃ a b c d e f, Path base s log.initial a ∧ log.initial.length = 17 ∧
    Call os base a b log.key ∧ Path base b log.middle c ∧ log.middle.length = 8 ∧
    Call os base c d log.iv ∧ Path base d log.last e ∧ log.last.length = 9 ∧
    Call os base e f log.hp ∧ Path base f log.final out ∧ log.final.length = 7 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = reg s 1 + 48 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1504 (pointers base s) s.mem.read8 out.mem.read8

end Quic.DeriveKeys.ARM64

namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.ExpandLabel.ARM64 (OS)

structure Grants (os : OS) (base : Address) (s : State) : Prop where
  codeEnd : (childPC base).toNat+164 ≤ 2^64
  codeFree : ∀ i < 164, clear s (offset (childPC base) i)
  loaded : ∀ t : State, (∀ a, t.mem.perm a = s.mem.perm a) →
    (∀ a, clear s a → t.mem.cells a = s.mem.cells a) → t.sp = stack s →
    ∀ d, Quic.DeriveKeys.ARM64.pointers (childPC base) t = args (pointers base s) s.mem.read8 d →
      Quic.DeriveKeys.ARM64.HasImage (childPC base) t.mem ∧
      (∀ i < 12, t.mem.canRead (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      (∀ i < 12, t.mem.canWrite (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      t.mem.canWrite (reg t 1+28) 4 = true ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) t

structure Trace where
  initial : List Event
  rx : Quic.DeriveKeys.ARM64.Trace
  middle : List Event
  tx : Quic.DeriveKeys.ARM64.Trace
  final : List Event

def Call (os : OS) (base : Address) (s t : State) (log : Quic.DeriveKeys.ARM64.Trace) :=
  (Quic.DeriveKeys.ARM64.Entry (childPC base) s ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) s) ∧
  Quic.DeriveKeys.ARM64.RunTo os (childPC base) s t log

def Run (os : OS) (base : Address) (s : State) (log : Trace) : Prop :=
  ∃ a b c d out, Path base s log.initial a ∧ log.initial.length = 17 ∧
    Call os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 10 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    reg out 0 = record (pointers base s) + 368 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1600 (pointers base s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.InstallKeys.ARM64
