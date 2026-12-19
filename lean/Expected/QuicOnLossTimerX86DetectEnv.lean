import Expected.QuicOnLossTimerX86Platform
import Expected.QuicOnLossTimerDetectorText
import Expected.QuicDetectLossX86

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def detectOS : OS → DetectLoss.Machine.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def detectLoad {os : OS} (a : Invocation os) : Load (detectOS os).profile := by
  cases os <;> exact a.calls 1

variable {os : OS}

structure DetectContext (a : Invocation os) (s : Cpu) (b : DetectLoss.Machine.X86_64.Invocation (detectOS os)) : Prop where
  initial : b.initial = s
  caller : b.caller = detectLoad a
  storage : DetectLoss.Machine.X86_64.buffers b = detector os.profile a.b
  readable : b.readable = a.readable
  writable : b.writable = a.writable
  executable : b.executable = a.executable

def DetectStable (a : Invocation os) (s : Cpu) : Prop :=
  ∀ v, ¬ Writable os.profile a.b v → s.mem.read v = a.initial.mem.read v

structure DetectLinks (a : Invocation os) where
  calls : DetectLoss.Registered.Children (detectLoad a)
  retire : RecordGone.Registered.Children (calls.load .retire)
  inner : RecordGone.X86_64.Links retire

structure DetectGrant {a : Invocation os} (d : DetectLinks a) (b : DetectLoss.Machine.X86_64.Invocation (detectOS os)) where
  space : DetectLoss.Machine.X86_64.SpaceEnv b d.calls
  lookup : DetectLoss.Machine.X86_64.RecordEnv b d.calls
  pc : DetectLoss.Machine.X86_64.PCEnv b d.calls
  image : DetectLoss.Machine.X86_64.RetireImage b d.calls
  cc : DetectLoss.Machine.X86_64.CCEnv b d.calls
  grants : ∀ {s v}, DetectLoss.Machine.X86_64.RetireContext b d.calls s v → DetectLoss.Machine.X86_64.RetireStable b s →
    DetectLoss.Machine.X86_64.RetireGrant d.retire d.inner v

def DetectGrant.deploy {a : Invocation os} {d : DetectLinks a} {b : DetectLoss.Machine.X86_64.Invocation (detectOS os)} (g : DetectGrant d b) :
    DetectLoss.Machine.X86_64.Deployment (detectLoad a) b :=
  ⟨d.calls,⟨d.retire,d.inner,g.grants⟩⟩

/-- Loading, platform resources and fixed descendant images. No child execution
    or return property is supplied by the caller. -/
structure DetectEnv (a : Invocation os) where
  links : DetectLinks a
  layout : DetectorText os.profile a.b
  incoming : ∀ s, DetectStable a s → DetectLoss.Registered.callerBinding (detectLoad a) (detector os.profile a.b)
    (s.mem.read)
  wrapper : ∀ s, DetectStable a s → DetectLoss.Registered.readsImage s.mem.read (detectLoad a).actualEntry DetectLoss.Registered.x86Image
  executable : ∀ v, ((detector os.profile a.b).code os.profile).Contains v → a.executable v ∧ canonical v = true
  grant : ∀ {s b}, DetectContext a s b → DetectStable a s → DetectGrant links b

variable {a : Invocation os} (z : DetectEnv a)

def detectRaw (s t : Cpu) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    DetectLoss.Machine.X86_64.rawReturn b (z.grant ctx stable).deploy t

abbrev DetectLog := DetectLoss.Machine.X86_64.History

def DetectRun (s : Cpu) (es : DetectLog) (t : Cpu) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    let nested := (z.grant ctx stable).deploy
    DetectLoss.Machine.X86_64.Ready (detectLoad a) b nested ∧ DetectLoss.Machine.X86_64.rawReturn b nested t ∧ DetectLoss.Machine.X86_64.Checked b nested es t ∧
      DetectLoss.Machine.X86_64.count es ≤ DetectLoss.Registered.budget (DetectLoss.Machine.X86_64.buffers b) b.input.x

end Quic.OnLossTimer.X86_64
