import Expected.QuicDetectLossARM64
import Expected.QuicOnAckARM64Platform
import Expected.QuicOnAckDetectLink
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

structure DetectContext (a : Invocation os) (s : Arm64.State) (b : DetectLoss.Machine.ARM64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = a.calls (Call.detect.index os.profile)
  storage : DetectLoss.Machine.ARM64.buffers b = detectBuffers os.profile a.b

structure DetectImage (a : Invocation os) : Prop where
  installed : residentText os.profile a.b ((detectBuffers os.profile a.b).code os.profile)
  image : DetectLoss.Machine.ARM64.HasImage (a.calls (Call.detect.index os.profile)).actualEntry a.initial.mem

def DetectStable (a : Invocation os) (s : Arm64.State) : Prop :=
  (∀ v, ¬ (a.b.state.Contains v ∨ (a.b.scratch os.profile).Contains v) →
    s.mem.read8 v = a.initial.mem.read8 v) ∧ ∀ v, s.mem.perm v = a.initial.mem.perm v


structure DetectLinks (a : Invocation os) where
  calls : DetectLoss.Registered.Children (a.calls (Call.detect.index os.profile))
  retire : RecordGone.Registered.Children (calls.load .retire)
  inner : RecordGone.ARM64.Links retire

structure DetectGrant {a : Invocation os} (d : DetectLinks a) (b : DetectLoss.Machine.ARM64.Invocation os) where
  space : DetectLoss.Machine.ARM64.SpaceEnv b d.calls
  lookup : DetectLoss.Machine.ARM64.RecordEnv b d.calls
  pc : DetectLoss.Machine.ARM64.PCEnv b d.calls
  image : DetectLoss.Machine.ARM64.RetireImage b d.calls
  cc : DetectLoss.Machine.ARM64.CCEnv b d.calls
  grants : ∀ {s v}, DetectLoss.Machine.ARM64.RetireContext b d.calls s v → DetectLoss.Machine.ARM64.RetireStable b s →
    DetectLoss.Machine.ARM64.RetireGrant d.retire d.inner v

def DetectGrant.deploy {a : Invocation os} {d : DetectLinks a} {b : DetectLoss.Machine.ARM64.Invocation os} (g : DetectGrant d b) :
    DetectLoss.Machine.ARM64.Deployment (a.calls (Call.detect.index os.profile)) b :=
  ⟨d.calls,⟨d.retire,d.inner,g.grants⟩⟩

/-- Loading, platform resources and fixed descendant images. No child execution
    or return property is supplied by the caller. -/
structure DetectEnv (a : Invocation os) where
  links : DetectLinks a
  grant : ∀ {s b}, DetectContext a s b → DetectStable a s → DetectGrant links b

variable {a : Invocation os} (z : DetectEnv a)

def detectRaw (s t : Arm64.State) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    DetectLoss.Machine.ARM64.rawReturn b (z.grant ctx stable).deploy t

abbrev DetectLog := DetectLoss.Machine.ARM64.History

def DetectRun (s : Arm64.State) (es : DetectLog) (t : Arm64.State) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    let nested := (z.grant ctx stable).deploy
    DetectLoss.Machine.ARM64.Ready (a.calls (Call.detect.index os.profile)) b nested ∧ DetectLoss.Machine.ARM64.rawReturn b nested t ∧ DetectLoss.Machine.ARM64.Checked b nested es t ∧
      DetectLoss.Machine.ARM64.count es ≤ DetectLoss.Registered.budget (DetectLoss.Machine.ARM64.buffers b) b.input.x

def detectChildren (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum DetectLoss.Machine.ARM64.History rest.Log
  run k s t := match k with
    | .detect => detectRaw z s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .detect,.inl es => DetectRun z s es t
    | .detect,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.ARM64
