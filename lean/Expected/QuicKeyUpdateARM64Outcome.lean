import Expected.QuicKeyUpdateARM64Entry

namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline
open Quic.MessageHash (offset)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.HeapFree.Registered (Event)

def Available (s t : State) :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧ (∀ a, clear s a → t.mem.cells a = s.mem.cells a) ∧
  t.sp = inner s ∧ t.status = .Running ∧ reg t 19 = reg s 19

structure Grants (os : OS) (base : Address) (s : State) : Prop where
  expand : ∀ t, Available s t → ∀ d,
    Quic.ExpandLabel.ARM64.pointers t = KeyUpdate.expand (pointers base s) d →
    Quic.ExpandLabel.ARM64.Environment os (expandPC base) t
  derive : ∀ t, Available s t →
    Quic.DeriveKeys.ARM64.pointers (childPC base) t = KeyUpdate.derive (pointers base s) s.mem.read8 →
      Quic.DeriveKeys.ARM64.HasImage (childPC base) t.mem ∧
      (∀ i < 12, t.mem.canRead (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      (∀ i < 12, t.mem.canWrite (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      t.mem.canWrite (reg t 1+28) 4 = true ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) t
  childEnd : (childPC base).toNat+164 ≤ 2^64
  childFree : ∀ i < 164, clear s (offset (childPC base) i)
  next : ∀ t, Available s t →
    Quic.NextRxKeys.ARM64.pointers (nextPC base) t = nextArgs (pointers base s) →
    Quic.NextRxKeys.ARM64.Environment (nextPC base) t ∧ Quic.NextRxKeys.ARM64.Grants os (nextPC base) t

structure Trace where
  initial : List Event
  save : List Quic.Copy.ARM64.Event
  promote : List Event
  move : List Quic.Copy.ARM64.Event
  start : List Event
  client : Quic.ExpandLabel.ARM64.Trace
  first : List Event
  copyClient : List Quic.Copy.ARM64.Event
  repeatStep : List Event
  server : Quic.ExpandLabel.ARM64.Trace
  second : List Event
  copyServer : List Quic.Copy.ARM64.Event
  setup : List Event
  tx : Quic.DeriveKeys.ARM64.Trace
  restore : List Event
  next : Quic.NextRxKeys.ARM64.Trace
  final : List Event

def Update (os : OS) (base : Address) (s t : State) (log : Quic.ExpandLabel.ARM64.Trace) :=
  Quic.ExpandLabel.ARM64.Entry os (expandPC base) s ∧
  Quic.ExpandLabel.ARM64.RunTo os (expandPC base) s t log

def Call (os : OS) (base : Address) (s t : State) (log : Quic.DeriveKeys.ARM64.Trace) :=
  (Quic.DeriveKeys.ARM64.Entry (childPC base) s ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) s) ∧
  Quic.DeriveKeys.ARM64.RunTo os (childPC base) s t log

def Next (os : OS) (base : Address) (s t : State) (log : Quic.NextRxKeys.ARM64.Trace) :=
  (Quic.NextRxKeys.ARM64.Entry (nextPC base) s ∧ Quic.NextRxKeys.ARM64.Grants os (nextPC base) s) ∧
  Quic.NextRxKeys.ARM64.RunTo os (nextPC base) s t log

def Run (os : OS) (base : Address) (s : State) (log : Trace) : Prop :=
  ∃ a b c d e f g h i j k l m n u v out,
    Path base s log.initial a ∧ log.initial.length = 20 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.save a b ∧ log.save.length = 42 ∧
    Path base b log.promote c ∧ log.promote.length = 13 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.move c d ∧ log.move.length = 42 ∧
    Path base d log.start e ∧ log.start.length = 13 ∧
    Update os base e f log.client ∧ Path base f log.first g ∧ log.first.length = 11 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.copyClient g h ∧ log.copyClient.length = 30 ∧
    Path base h log.repeatStep i ∧ log.repeatStep.length = 15 ∧
    Update os base i j log.server ∧ Path base j log.second k ∧ log.second.length = 11 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.copyServer k l ∧ log.copyServer.length = 30 ∧
    Path base l log.setup m ∧ log.setup.length = 16 ∧
    Call os base m n log.tx ∧ Path base n log.restore u ∧ log.restore.length = 3 ∧
    Next os base u v log.next ∧ Path base v log.final out ∧ log.final.length = 14 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    reg out 0 = reg s 19 + 1944 ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Post (bottom s) 1824 (pointers base s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.KeyUpdate.ARM64
