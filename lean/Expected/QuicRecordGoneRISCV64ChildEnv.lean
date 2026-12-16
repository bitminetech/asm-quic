import Expected.QuicRefAckedRISCV64Checked
import Expected.QuicRefLostRISCV64Checked
import Expected.QuicRecordGoneRISCV64SpaceEnv
import Expected.QuicRecordGoneRISCV64Install

noncomputable section

namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

variable {l : Load .linuxRV}

def Stable (a : Invocation) (s : RAMMachine) : Prop :=
  CallFrame a s

structure Links (d : Children l) where
  ack : RefAcked.Registered.Children (d.load .ack)
  ackStream : StreamAcked.Registered.Children (ack.load .stream)
  loss : RefLost.Registered.Children (d.load .loss)
  lossStream : RefLost.Registered.LossLink loss

variable {d : Children l}

structure AckGrant (u : Links d) (b : RefAcked.RISCV64.Invocation) where
  find : RefAcked.RISCV64.FindEnv b u.ack
  reset : RefAcked.RISCV64.MarkEnv b u.ack
  stream : RefAcked.RISCV64.StreamEnv b u.ack u.ackStream

structure LossGrant (u : Links d) (b : RefLost.RISCV64.Invocation) where
  find : RefLost.RISCV64.FindEnv b u.loss
  space : RefLost.RISCV64.SpaceEnv b u.loss
  stream : RefLost.RISCV64.StreamEnv b u.lossStream

def AckGrant.deploy {u : Links d} {b : RefAcked.RISCV64.Invocation} (g : AckGrant u b) :
    RefAcked.RISCV64.Deployment (d.load .ack) b :=
  ⟨u.ack,u.ackStream,g.find⟩

def LossGrant.deploy {u : Links d} {b : RefLost.RISCV64.Invocation} (g : LossGrant u b) :
    RefLost.RISCV64.Deployment (d.load .loss) b :=
  ⟨u.loss,u.lossStream,g.stream,g.find,g.space⟩

/-- All frames use the same linkage. The loader provides descendant text,
    permissions and translation grants for any permitted arena and stack contents. -/
structure HandlerEnv (a : Invocation) (d : Children l) where
  links : Links d
  ack : ∀ {s b}, AckContext a d s b → Stable a s → AckGrant links b
  loss : ∀ {s b}, LossContext a d s b → Stable a s → LossGrant links b

variable {a : Invocation} (y : HandlerEnv a d)

def ackRaw (s t : RAMMachine) :=
  ∃ b, ∃ ctx : AckContext a d s b, ∃ stable : Stable a s,
    RefAcked.RISCV64.rawReturn b (y.ack ctx stable).deploy t

def AckRun (s : RAMMachine) (log : RefAcked.RISCV64.History) (t : RAMMachine) :=
  ∃ b, ∃ ctx : AckContext a d s b, ∃ stable : Stable a s,
    let z := (y.ack ctx stable).deploy
    RefAcked.RISCV64.Ready (d.load .ack) b z ∧ RefAcked.RISCV64.Checked b z log t ∧
      RefAcked.RISCV64.rawReturn b z t

def lossRaw (s t : RAMMachine) :=
  ∃ b, ∃ ctx : LossContext a d s b, ∃ stable : Stable a s,
    RefLost.RISCV64.rawReturn b (y.loss ctx stable).deploy t

def LossRun (s : RAMMachine) (log : RefLost.RISCV64.History) (t : RAMMachine) :=
  ∃ b, ∃ ctx : LossContext a d s b, ∃ stable : Stable a s,
    let z := (y.loss ctx stable).deploy
    RefLost.RISCV64.Ready (d.load .loss) b z ∧ RefLost.RISCV64.Checked b z log t ∧
      RefLost.RISCV64.rawReturn b z t

end Quic.RecordGone.RISCV64