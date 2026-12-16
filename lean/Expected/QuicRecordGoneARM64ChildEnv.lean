import Expected.QuicRefAckedARM64Checked
import Expected.QuicRefLostARM64Checked
import Expected.QuicRecordGoneARM64SpaceEnv
import Expected.QuicRecordGoneARM64Install

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

variable {os : OS} {l : Load os.profile}

def Stable (a : Invocation os) (s : State) : Prop :=
  (∀ v, ¬ ((buffers a).ram.Contains v ∨ ((buffers a).stackWrite os.profile).Contains v) →
    s.mem.read8 v = a.initial.mem.read8 v) ∧ ∀ v, s.mem.perm v = a.initial.mem.perm v

structure Links (d : Children l) where
  ack : RefAcked.Registered.Children (d.load .ack)
  ackStream : StreamAcked.Registered.Children (ack.load .stream)
  loss : RefLost.Registered.Children (d.load .loss)
  lossStream : RefLost.Registered.LossLink loss

variable {d : Children l}

structure AckGrant (u : Links d) (b : RefAcked.ARM64.Invocation os) where
  find : RefAcked.ARM64.FindEnv b u.ack
  reset : RefAcked.ARM64.MarkEnv b u.ack
  stream : RefAcked.ARM64.StreamEnv b u.ack u.ackStream

structure LossGrant (u : Links d) (b : RefLost.ARM64.Invocation os) where
  find : RefLost.ARM64.FindEnv b u.loss
  space : RefLost.ARM64.SpaceEnv b u.loss
  stream : RefLost.ARM64.StreamEnv b u.lossStream

def AckGrant.deploy {u : Links d} {b : RefAcked.ARM64.Invocation os} (_g : AckGrant u b) :
    RefAcked.ARM64.Deployment (d.load .ack) b :=
  ⟨u.ack,u.ackStream⟩

def LossGrant.deploy {u : Links d} {b : RefLost.ARM64.Invocation os} (g : LossGrant u b) :
    RefLost.ARM64.Deployment (d.load .loss) b :=
  ⟨u.loss,u.lossStream,g.stream⟩

/-- All frames use the same linkage. The loader provides descendant text,
    permissions and translation grants for any permitted arena and stack contents. -/
structure HandlerEnv (a : Invocation os) (d : Children l) where
  links : Links d
  ack : ∀ {s b}, AckContext a d s b → Stable a s → AckGrant links b
  loss : ∀ {s b}, LossContext a d s b → Stable a s → LossGrant links b

variable {a : Invocation os} (y : HandlerEnv a d)

def ackRaw (s t : State) :=
  ∃ b, ∃ ctx : AckContext a d s b, ∃ stable : Stable a s,
    RefAcked.ARM64.rawReturn b (y.ack ctx stable).deploy t

def AckRun (s : State) (log : RefAcked.ARM64.History) (t : State) :=
  ∃ b, ∃ ctx : AckContext a d s b, ∃ stable : Stable a s,
    let z := (y.ack ctx stable).deploy
    RefAcked.ARM64.Ready (d.load .ack) b z ∧ RefAcked.ARM64.Checked b z log t ∧
      RefAcked.ARM64.rawReturn b z t

def lossRaw (s t : State) :=
  ∃ b, ∃ ctx : LossContext a d s b, ∃ stable : Stable a s,
    RefLost.ARM64.rawReturn b (y.loss ctx stable).deploy t

def LossRun (s : State) (log : RefLost.ARM64.History) (t : State) :=
  ∃ b, ∃ ctx : LossContext a d s b, ∃ stable : Stable a s,
    let z := (y.loss ctx stable).deploy
    RefLost.ARM64.Ready (d.load .loss) b z ∧ RefLost.ARM64.Checked b z log t ∧
      RefLost.ARM64.rawReturn b z t

end Quic.RecordGone.ARM64