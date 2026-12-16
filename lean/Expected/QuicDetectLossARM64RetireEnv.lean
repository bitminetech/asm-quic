import Expected.QuicRecordGoneARM64Checked
import Expected.QuicDetectLossARM64Invocation
import Expected.QuicDetectLossSites
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

variable {os : OS} {l : Load os.profile}

structure RetireContext (a : Invocation os) (d : Children l) (s : State) (b : RecordGone.ARM64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .retire
  storage : RecordGone.ARM64.buffers b = retireBuffers (buffers a) d

structure RetireImage (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) ((retireBuffers (buffers a) d).code os.profile)
  image : RecordGone.ARM64.HasImage (d.load .retire).actualEntry a.initial.mem

def RetireStable (a : Invocation os) (s : State) : Prop :=
  (∀ v, ¬ ((buffers a).ram.Contains v ∨ ((buffers a).stackWrite os.profile).Contains v) →
    s.mem.read8 v = a.initial.mem.read8 v) ∧ ∀ v, s.mem.perm v = a.initial.mem.perm v

variable {d : Children l}

structure RetireGrant {k : Load os.profile} (u : RecordGone.Registered.Children k) (desc : RecordGone.ARM64.Links u) (b : RecordGone.ARM64.Invocation os) where
  space : RecordGone.ARM64.SpaceEnv b u
  ack : RecordGone.ARM64.AckImage b u
  loss : RecordGone.ARM64.LossImage b u
  onAck : ∀ {s v}, RecordGone.ARM64.AckContext b u s v → RecordGone.ARM64.Stable b s → RecordGone.ARM64.AckGrant desc v
  onLoss : ∀ {s v}, RecordGone.ARM64.LossContext b u s v → RecordGone.ARM64.Stable b s → RecordGone.ARM64.LossGrant desc v

def RetireGrant.deploy {k : Load os.profile} {u : RecordGone.Registered.Children k} {desc : RecordGone.ARM64.Links u}
    {b : RecordGone.ARM64.Invocation os} (g : RetireGrant u desc b) : RecordGone.ARM64.Deployment k b :=
  ⟨u,⟨desc,g.onAck,g.onLoss⟩⟩

/-- One descendant installation for all retirement calls, invariant under
    the detector's permitted state and stack writes. -/
structure RetireEnv (a : Invocation os) (d : Children l) where
  links : RecordGone.Registered.Children (d.load .retire)
  descendants : RecordGone.ARM64.Links links
  grant : ∀ {s b}, RetireContext a d s b → RetireStable a s → RetireGrant links descendants b

variable {a : Invocation os} (y : RetireEnv a d)

def retireRaw (s t : State) :=
  ∃ b, ∃ ctx : RetireContext a d s b, ∃ stable : RetireStable a s,
    RecordGone.ARM64.rawReturn b (y.grant ctx stable).deploy t

def RetireRun (s : State) (log : RecordGone.ARM64.History) (t : State) :=
  ∃ b, ∃ ctx : RetireContext a d s b, ∃ stable : RetireStable a s,
    let z : RecordGone.ARM64.Deployment (d.load .retire) b := (y.grant ctx stable).deploy
    RecordGone.ARM64.Ready (d.load .retire) b z ∧ RecordGone.ARM64.Checked b z log t ∧
      RecordGone.ARM64.rawReturn b z t

end Quic.DetectLoss.Machine.ARM64
