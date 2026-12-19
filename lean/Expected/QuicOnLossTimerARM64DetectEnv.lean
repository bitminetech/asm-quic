import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicOnLossTimerDetectorText
import Expected.QuicDetectLossARM64

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def detectOS : OS → DetectLoss.Machine.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def detectLoad {os : OS} (a : Invocation os) : Load (detectOS os).profile := by
  cases os <;> exact a.calls 1

variable {os : OS}

structure DetectContext (a : Invocation os) (s : State) (b : DetectLoss.Machine.ARM64.Invocation (detectOS os)) : Prop where
  initial : b.initial = s
  caller : b.caller = detectLoad a
  storage : DetectLoss.Machine.ARM64.buffers b = detector os.profile a.b

def DetectStable (a : Invocation os) (s : State) : Prop :=
  (∀ v, ¬ Writable os.profile a.b v → s.mem.read8 v = a.initial.mem.read8 v) ∧
  ∀ v, s.mem.perm v = a.initial.mem.perm v

structure DetectLinks (a : Invocation os) where
  calls : DetectLoss.Registered.Children (detectLoad a)
  retire : RecordGone.Registered.Children (calls.load .retire)
  inner : RecordGone.ARM64.Links retire

structure DetectGrant {a : Invocation os} (d : DetectLinks a) (b : DetectLoss.Machine.ARM64.Invocation (detectOS os)) where
  space : DetectLoss.Machine.ARM64.SpaceEnv b d.calls
  lookup : DetectLoss.Machine.ARM64.RecordEnv b d.calls
  pc : DetectLoss.Machine.ARM64.PCEnv b d.calls
  image : DetectLoss.Machine.ARM64.RetireImage b d.calls
  cc : DetectLoss.Machine.ARM64.CCEnv b d.calls
  grants : ∀ {s v}, DetectLoss.Machine.ARM64.RetireContext b d.calls s v → DetectLoss.Machine.ARM64.RetireStable b s →
    DetectLoss.Machine.ARM64.RetireGrant d.retire d.inner v

def DetectGrant.deploy {a : Invocation os} {d : DetectLinks a} {b : DetectLoss.Machine.ARM64.Invocation (detectOS os)} (g : DetectGrant d b) :
    DetectLoss.Machine.ARM64.Deployment (detectLoad a) b :=
  ⟨d.calls,⟨d.retire,d.inner,g.grants⟩⟩

/-- Loading, platform resources and fixed descendant images. No child execution
    or return property is supplied by the caller. -/
structure DetectEnv (a : Invocation os) where
  links : DetectLinks a
  layout : DetectorText os.profile a.b
  incoming : ∀ s, DetectStable a s → DetectLoss.Registered.callerBinding (detectLoad a) (detector os.profile a.b)
    (s.mem.read8)
  wrapper : ∀ s, DetectStable a s → DetectLoss.Machine.ARM64.HasImage (detectLoad a).actualEntry s.mem
  grant : ∀ {s b}, DetectContext a s b → DetectStable a s → DetectGrant links b

variable {a : Invocation os} (z : DetectEnv a)

def detectRaw (s t : State) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    DetectLoss.Machine.ARM64.rawReturn b (z.grant ctx stable).deploy t

abbrev DetectLog := DetectLoss.Machine.ARM64.History

def DetectRun (s : State) (es : DetectLog) (t : State) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    let nested := (z.grant ctx stable).deploy
    DetectLoss.Machine.ARM64.Ready (detectLoad a) b nested ∧ DetectLoss.Machine.ARM64.rawReturn b nested t ∧ DetectLoss.Machine.ARM64.Checked b nested es t ∧
      DetectLoss.Machine.ARM64.count es ≤ DetectLoss.Registered.budget (DetectLoss.Machine.ARM64.buffers b) b.input.x

end Quic.OnLossTimer.ARM64
