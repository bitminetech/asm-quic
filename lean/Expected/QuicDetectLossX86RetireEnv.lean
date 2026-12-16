import Expected.QuicRecordGoneX86Checked
import Expected.QuicDetectLossX86Invocation
import Expected.QuicDetectLossSites
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

variable {os : OS} {l : Load os.profile}

structure RetireContext (a : Invocation os) (d : Children l) (s : Cpu) (b : RecordGone.X86_64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .retire
  storage : RecordGone.X86_64.buffers b = retireBuffers (buffers a) d
  readable : b.readable = a.readable
  writable : b.writable = a.writable
  executable : b.executable = a.executable

structure RetireImage (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) ((retireBuffers (buffers a) d).code os.profile)
  image : readsImage a.initial.mem.read (d.load .retire).actualEntry RecordGone.Registered.x86Image
  executable : ∀ v, ((retireBuffers (buffers a) d).code os.profile).Contains v → a.executable v ∧ canonical v = true

def RetireStable (a : Invocation os) (s : Cpu) : Prop :=
  ∀ v, ¬ ((buffers a).ram.Contains v ∨ ((buffers a).stackWrite os.profile).Contains v) →
    s.mem.read v = a.initial.mem.read v

variable {d : Children l}

structure RetireGrant {k : Load os.profile} (u : RecordGone.Registered.Children k) (desc : RecordGone.X86_64.Links u) (b : RecordGone.X86_64.Invocation os) where
  space : RecordGone.X86_64.SpaceEnv b u
  ack : RecordGone.X86_64.AckImage b u
  loss : RecordGone.X86_64.LossImage b u
  onAck : ∀ {s v}, RecordGone.X86_64.AckContext b u s v → RecordGone.X86_64.Stable b s → RecordGone.X86_64.AckGrant desc v
  onLoss : ∀ {s v}, RecordGone.X86_64.LossContext b u s v → RecordGone.X86_64.Stable b s → RecordGone.X86_64.LossGrant desc v

def RetireGrant.deploy {k : Load os.profile} {u : RecordGone.Registered.Children k} {desc : RecordGone.X86_64.Links u}
    {b : RecordGone.X86_64.Invocation os} (g : RetireGrant u desc b) : RecordGone.X86_64.Deployment k b :=
  ⟨u,⟨desc,g.onAck,g.onLoss⟩⟩

/-- One descendant installation for all retirement calls, invariant under
    the detector's permitted state and stack writes. -/
structure RetireEnv (a : Invocation os) (d : Children l) where
  links : RecordGone.Registered.Children (d.load .retire)
  descendants : RecordGone.X86_64.Links links
  grant : ∀ {s b}, RetireContext a d s b → RetireStable a s → RetireGrant links descendants b

variable {a : Invocation os} (y : RetireEnv a d)

def retireRaw (s t : Cpu) :=
  ∃ b, ∃ ctx : RetireContext a d s b, ∃ stable : RetireStable a s,
    RecordGone.X86_64.rawReturn b (y.grant ctx stable).deploy t

def RetireRun (s : Cpu) (log : RecordGone.X86_64.History) (t : Cpu) :=
  ∃ b, ∃ ctx : RetireContext a d s b, ∃ stable : RetireStable a s,
    let z : RecordGone.X86_64.Deployment (d.load .retire) b := (y.grant ctx stable).deploy
    RecordGone.X86_64.Ready (d.load .retire) b z ∧ RecordGone.X86_64.Checked b z log t ∧
      RecordGone.X86_64.rawReturn b z t

end Quic.DetectLoss.Machine.X86_64
