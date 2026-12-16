import Expected.QuicRefAckedX86Checked
import Expected.QuicRefLostX86Checked
import Expected.QuicRecordGoneX86SpaceEnv
import Expected.QuicRecordGoneX86Install

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

variable {os : OS} {l : Load os.profile}

def Stable (a : Invocation os) (s : Cpu) : Prop :=
  ∀ v, ¬ ((buffers a).ram.Contains v ∨ ((buffers a).stackWrite os.profile).Contains v) →
    s.mem.read v = a.initial.mem.read v

structure Links (d : Children l) where
  ack : RefAcked.Registered.Children (d.load .ack)
  ackStream : StreamAcked.Registered.Children (ack.load .stream)
  loss : RefLost.Registered.Children (d.load .loss)
  lossStream : RefLost.Registered.LossLink loss

variable {d : Children l}

structure AckGrant (u : Links d) (b : RefAcked.X86_64.Invocation os) where
  find : RefAcked.X86_64.FindEnv b u.ack
  reset : RefAcked.X86_64.MarkEnv b u.ack
  stream : RefAcked.X86_64.StreamEnv b u.ack u.ackStream

structure LossGrant (u : Links d) (b : RefLost.X86_64.Invocation os) where
  find : RefLost.X86_64.FindEnv b u.loss
  space : RefLost.X86_64.SpaceEnv b u.loss
  stream : RefLost.X86_64.StreamEnv b u.lossStream

def AckGrant.deploy {u : Links d} {b : RefAcked.X86_64.Invocation os} (_g : AckGrant u b) :
    RefAcked.X86_64.Deployment (d.load .ack) b :=
  ⟨u.ack,u.ackStream⟩

def LossGrant.deploy {u : Links d} {b : RefLost.X86_64.Invocation os} (g : LossGrant u b) :
    RefLost.X86_64.Deployment (d.load .loss) b :=
  ⟨u.loss,u.lossStream,g.stream⟩

/-- All frames use the same linkage. The loader provides descendant text,
    permissions and translation grants for any permitted arena and stack contents. -/
structure HandlerEnv (a : Invocation os) (d : Children l) where
  links : Links d
  ack : ∀ {s b}, AckContext a d s b → Stable a s → AckGrant links b
  loss : ∀ {s b}, LossContext a d s b → Stable a s → LossGrant links b

variable {a : Invocation os} (y : HandlerEnv a d)

def ackRaw (s t : Cpu) :=
  ∃ b, ∃ ctx : AckContext a d s b, ∃ stable : Stable a s,
    RefAcked.X86_64.rawReturn b (y.ack ctx stable).deploy t

def AckRun (s : Cpu) (log : RefAcked.X86_64.History) (t : Cpu) :=
  ∃ b, ∃ ctx : AckContext a d s b, ∃ stable : Stable a s,
    let z := (y.ack ctx stable).deploy
    RefAcked.X86_64.Ready (d.load .ack) b z ∧ RefAcked.X86_64.Checked b z log t ∧
      RefAcked.X86_64.rawReturn b z t

def lossRaw (s t : Cpu) :=
  ∃ b, ∃ ctx : LossContext a d s b, ∃ stable : Stable a s,
    RefLost.X86_64.rawReturn b (y.loss ctx stable).deploy t

def LossRun (s : Cpu) (log : RefLost.X86_64.History) (t : Cpu) :=
  ∃ b, ∃ ctx : LossContext a d s b, ∃ stable : Stable a s,
    let z := (y.loss ctx stable).deploy
    RefLost.X86_64.Ready (d.load .loss) b z ∧ RefLost.X86_64.Checked b z log t ∧
      RefLost.X86_64.rawReturn b z t

end Quic.RecordGone.X86_64