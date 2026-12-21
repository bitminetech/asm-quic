import Expected.QuicOnAckARM64Platform
import Expected.QuicRecordGoneARM64Checked
import Proofs.QuicOnAckGoneLink
import Expected.QuicOnAckRecordCall

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

variable {os : OS} {l : Load os.profile}

structure GoneContext (a : Invocation os) (s : Arm64.State) (b : RecordGone.ARM64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = a.calls (Call.retire.index os.profile)
  storage : RecordGone.ARM64.buffers b = goneBuffers os.profile a.b

structure GoneImage (a : Invocation os) : Prop where
  installed : residentText os.profile a.b ((goneBuffers os.profile a.b).code os.profile)
  image : RecordGone.ARM64.HasImage (a.calls (Call.retire.index os.profile)).actualEntry a.initial.mem

def GoneStable (a : Invocation os) (s : Arm64.State) : Prop :=
  (∀ v, ¬ (a.b.state.Contains v ∨ (a.b.scratch os.profile).Contains v) →
    s.mem.read8 v = a.initial.mem.read8 v) ∧ ∀ v, s.mem.perm v = a.initial.mem.perm v


structure GoneGrant {k : Load os.profile} (u : RecordGone.Registered.Children k) (desc : RecordGone.ARM64.Links u) (b : RecordGone.ARM64.Invocation os) where
  space : RecordGone.ARM64.SpaceEnv b u
  ack : RecordGone.ARM64.AckImage b u
  loss : RecordGone.ARM64.LossImage b u
  onAck : ∀ {s v}, RecordGone.ARM64.AckContext b u s v → RecordGone.ARM64.Stable b s → RecordGone.ARM64.AckGrant desc v
  onLoss : ∀ {s v}, RecordGone.ARM64.LossContext b u s v → RecordGone.ARM64.Stable b s → RecordGone.ARM64.LossGrant desc v

def GoneGrant.deploy {k : Load os.profile} {u : RecordGone.Registered.Children k} {desc : RecordGone.ARM64.Links u}
    {b : RecordGone.ARM64.Invocation os} (g : GoneGrant u desc b) : RecordGone.ARM64.Deployment k b :=
  ⟨u,⟨desc,g.onAck,g.onLoss⟩⟩

/-- One descendant installation for all retirement calls, invariant under
    the ACK routine's permitted state and stack writes. -/
structure GoneEnv (a : Invocation os) where
  links : RecordGone.Registered.Children (a.calls (Call.retire.index os.profile))
  descendants : RecordGone.ARM64.Links links
  grant : ∀ {s b}, GoneContext a s b → GoneStable a s → GoneGrant links descendants b

variable {a : Invocation os} (y : GoneEnv a)

def goneRaw (s t : Arm64.State) :=
  ∃ b, ∃ ctx : GoneContext a s b, ∃ stable : GoneStable a s,
    RecordGone.ARM64.rawReturn b (y.grant ctx stable).deploy t

def GoneRun (s : Arm64.State) (log : RecordGone.ARM64.History) (t : Arm64.State) :=
  ∃ b, ∃ ctx : GoneContext a s b, ∃ stable : GoneStable a s,
    let z : RecordGone.ARM64.Deployment (a.calls (Call.retire.index os.profile)) b := (y.grant ctx stable).deploy
    RecordGone.ARM64.Ready (a.calls (Call.retire.index os.profile)) b z ∧ RecordGone.ARM64.Checked b z log t ∧
      RecordGone.ARM64.rawReturn b z t

def goneChildren (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum RecordGone.ARM64.History rest.Log
  run k s t := match k with
    | .gone => goneRaw y s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .gone,.inl es => GoneRun y s es t
    | .gone,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.ARM64
