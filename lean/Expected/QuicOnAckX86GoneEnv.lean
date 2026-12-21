import Expected.QuicOnAckX86Platform
import Expected.QuicRecordGoneX86Checked
import Proofs.QuicOnAckGoneLink
import Expected.QuicOnAckRecordCall

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

variable {os : OS} {l : Load os.profile}

structure GoneContext (a : Invocation os) (s : Cpu) (b : RecordGone.X86_64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = a.calls (Call.retire.index os.profile)
  storage : RecordGone.X86_64.buffers b = goneBuffers os.profile a.b
  readable : b.readable = a.readable
  writable : b.writable = a.writable
  executable : b.executable = a.executable

structure GoneImage (a : Invocation os) : Prop where
  installed : residentText os.profile a.b ((goneBuffers os.profile a.b).code os.profile)
  image : readsImage a.initial.mem.read (a.calls (Call.retire.index os.profile)).actualEntry RecordGone.Registered.x86Image
  executable : ∀ v, ((goneBuffers os.profile a.b).code os.profile).Contains v → a.executable v ∧ canonical v = true

def GoneStable (a : Invocation os) (s : Cpu) : Prop :=
  ∀ v, ¬ (a.b.state.Contains v ∨ (a.b.scratch os.profile).Contains v) →
    s.mem.read v = a.initial.mem.read v


structure GoneGrant {k : Load os.profile} (u : RecordGone.Registered.Children k) (desc : RecordGone.X86_64.Links u) (b : RecordGone.X86_64.Invocation os) where
  space : RecordGone.X86_64.SpaceEnv b u
  ack : RecordGone.X86_64.AckImage b u
  loss : RecordGone.X86_64.LossImage b u
  onAck : ∀ {s v}, RecordGone.X86_64.AckContext b u s v → RecordGone.X86_64.Stable b s → RecordGone.X86_64.AckGrant desc v
  onLoss : ∀ {s v}, RecordGone.X86_64.LossContext b u s v → RecordGone.X86_64.Stable b s → RecordGone.X86_64.LossGrant desc v

def GoneGrant.deploy {k : Load os.profile} {u : RecordGone.Registered.Children k} {desc : RecordGone.X86_64.Links u}
    {b : RecordGone.X86_64.Invocation os} (g : GoneGrant u desc b) : RecordGone.X86_64.Deployment k b :=
  ⟨u,⟨desc,g.onAck,g.onLoss⟩⟩

/-- One descendant installation for all retirement calls, invariant under
    the ACK routine's permitted state and stack writes. -/
structure GoneEnv (a : Invocation os) where
  links : RecordGone.Registered.Children (a.calls (Call.retire.index os.profile))
  descendants : RecordGone.X86_64.Links links
  grant : ∀ {s b}, GoneContext a s b → GoneStable a s → GoneGrant links descendants b

variable {a : Invocation os} (y : GoneEnv a)

def goneRaw (s t : Cpu) :=
  ∃ b, ∃ ctx : GoneContext a s b, ∃ stable : GoneStable a s,
    RecordGone.X86_64.rawReturn b (y.grant ctx stable).deploy t

def GoneRun (s : Cpu) (log : RecordGone.X86_64.History) (t : Cpu) :=
  ∃ b, ∃ ctx : GoneContext a s b, ∃ stable : GoneStable a s,
    let z : RecordGone.X86_64.Deployment (a.calls (Call.retire.index os.profile)) b := (y.grant ctx stable).deploy
    RecordGone.X86_64.Ready (a.calls (Call.retire.index os.profile)) b z ∧ RecordGone.X86_64.Checked b z log t ∧
      RecordGone.X86_64.rawReturn b z t

def goneChildren (rest : Children Cpu) : Children Cpu where
  Log := Sum RecordGone.X86_64.History rest.Log
  run k s t := match k with
    | .gone => goneRaw y s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .gone,.inl es => GoneRun y s es t
    | .gone,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.X86_64
