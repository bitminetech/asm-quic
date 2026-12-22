import Expected.QuicInitialDeriveARM64Front
import Expected.QuicHandshakeKeysARM64Outcome
import Expected.QuicInstallKeysARM64Outcome
namespace Quic.InitialDerive.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)


def Available (s t : State) :=
  t.sp = work s ∧ t.status = .Running ∧ (∀ a, t.mem.perm a = s.mem.perm a) ∧
    ∀ a, free s a → t.mem.cells a = s.mem.cells a

structure Grants (os : OS) (base : Address) (s : State) : Prop where
  extract : ExtractCode os base s
  expand : ∀ t, Available s t → ∀ d,
    Quic.ExpandLabel.ARM64.pointers t = InitialDerive.expand (pointers base s) (atByte (bottom s) 1600) (atByte (bottom s) 1632) d →
    Quic.ExpandLabel.ARM64.Environment os (expandPC base) t
  derive : ∀ t, Available s t → ∀ d,
    Quic.DeriveKeys.ARM64.pointers (derivePC base) t = InitialDerive.derive (pointers base s) (atByte (bottom s) 1632) d →
      Quic.DeriveKeys.ARM64.HasImage (derivePC base) t.mem ∧
      (∀ i < 12, t.mem.canRead (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      (∀ i < 12, t.mem.canWrite (offset (Quic.DeriveKeys.ARM64.stack t) (8*i)) 8 = true) ∧
      t.mem.canWrite (reg t 1+28) 4 = true ∧ Quic.DeriveKeys.ARM64.Grants os (derivePC base) t
  childEnd : (derivePC base).toNat+164 ≤ 2^64
  childFree : ∀ i < 164, free s (atByte (derivePC base) i)

def Update (os : OS) (base : Address) (s t : State) (log : Quic.ExpandLabel.ARM64.Trace) :=
  Quic.ExpandLabel.ARM64.Entry os (expandPC base) s ∧
  Quic.ExpandLabel.ARM64.RunTo os (expandPC base) s t log

def Call (os : OS) (base : Address) (s t : State) (log : Quic.DeriveKeys.ARM64.Trace) :=
  (Quic.DeriveKeys.ARM64.Entry (derivePC base) s ∧ Quic.DeriveKeys.ARM64.Grants os (derivePC base) s) ∧
  Quic.DeriveKeys.ARM64.RunTo os (derivePC base) s t log

structure SideLog where
  setup : List Event
  expand : Quic.ExpandLabel.ARM64.Trace
  prepare : List Event
  derive : Quic.DeriveKeys.ARM64.Trace

def SideRun (os : OS) (base : Address) (s out : State) (log : SideLog) :=
  ∃ a b c, Path (win os) base s log.setup a ∧ log.setup.length = 8 ∧
    Update os base a b log.expand ∧
    Path (win os) base b log.prepare c ∧ log.prepare.length = 3 ∧ Call os base c out log.derive

structure Trace where
  front : Front
  client : SideLog
  server : SideLog
  restore : List Event

def Run (os : OS) (base : Address) (s : State) (log : Trace) :=
  ∃ a b c out, Start os base s log.front a ∧
    SideRun os base a b log.client ∧ SideRun os base b c log.server ∧
    Path (win os) base c log.restore out ∧ log.restore.length = 8 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧ reg out 0 = reg s 0+96 ∧
    (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
    Post (bottom s) 1904 (pointers base s) (count s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry os base s ∧ Grants os base s →
    Entry os base t ∧ Grants os base t → Public s t →
    ∃ trace, Run os base s trace ∧ Run os base t trace

end Quic.InitialDerive.ARM64
