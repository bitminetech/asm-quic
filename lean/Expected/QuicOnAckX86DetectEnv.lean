import Expected.QuicDetectLossX86
import Expected.QuicOnAckDetectLink
import Expected.QuicOnAckRecordCall
import Expected.QuicOnAckX86Platform

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

variable {os : OS} {l : Load os.profile}

structure DetectContext (a : Invocation os) (s : Cpu) (b : DetectLoss.Machine.X86_64.Invocation os) : Prop where
  initial : b.initial = s
  caller : b.caller = a.calls (Call.detect.index os.profile)
  storage : DetectLoss.Machine.X86_64.buffers b = detectBuffers os.profile a.b
  readable : b.readable = a.readable
  writable : b.writable = a.writable
  executable : b.executable = a.executable

structure DetectImage (a : Invocation os) : Prop where
  installed : residentText os.profile a.b ((detectBuffers os.profile a.b).code os.profile)
  image : readsImage a.initial.mem.read (a.calls (Call.detect.index os.profile)).actualEntry DetectLoss.Registered.x86Image
  executable : ∀ v, ((detectBuffers os.profile a.b).code os.profile).Contains v → a.executable v ∧ canonical v = true

def DetectStable (a : Invocation os) (s : Cpu) : Prop :=
  ∀ v, ¬ (a.b.state.Contains v ∨ (a.b.scratch os.profile).Contains v) →
    s.mem.read v = a.initial.mem.read v


structure DetectLinks (a : Invocation os) where
  calls : DetectLoss.Registered.Children (a.calls (Call.detect.index os.profile))
  retire : RecordGone.Registered.Children (calls.load .retire)
  inner : RecordGone.X86_64.Links retire

structure DetectGrant {a : Invocation os} (d : DetectLinks a) (b : DetectLoss.Machine.X86_64.Invocation os) where
  space : DetectLoss.Machine.X86_64.SpaceEnv b d.calls
  lookup : DetectLoss.Machine.X86_64.RecordEnv b d.calls
  pc : DetectLoss.Machine.X86_64.PCEnv b d.calls
  image : DetectLoss.Machine.X86_64.RetireImage b d.calls
  cc : DetectLoss.Machine.X86_64.CCEnv b d.calls
  grants : ∀ {s v}, DetectLoss.Machine.X86_64.RetireContext b d.calls s v → DetectLoss.Machine.X86_64.RetireStable b s →
    DetectLoss.Machine.X86_64.RetireGrant d.retire d.inner v

def DetectGrant.deploy {a : Invocation os} {d : DetectLinks a} {b : DetectLoss.Machine.X86_64.Invocation os} (g : DetectGrant d b) :
    DetectLoss.Machine.X86_64.Deployment (a.calls (Call.detect.index os.profile)) b :=
  ⟨d.calls,⟨d.retire,d.inner,g.grants⟩⟩

/-- Loading, platform resources and fixed descendant images. No child execution
    or return property is supplied by the caller. -/
structure DetectEnv (a : Invocation os) where
  links : DetectLinks a
  grant : ∀ {s b}, DetectContext a s b → DetectStable a s → DetectGrant links b

variable {a : Invocation os} (z : DetectEnv a)

def detectRaw (s t : Cpu) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    DetectLoss.Machine.X86_64.rawReturn b (z.grant ctx stable).deploy t

abbrev DetectLog := DetectLoss.Machine.X86_64.History

def DetectRun (s : Cpu) (es : DetectLog) (t : Cpu) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    let nested := (z.grant ctx stable).deploy
    DetectLoss.Machine.X86_64.Ready (a.calls (Call.detect.index os.profile)) b nested ∧ DetectLoss.Machine.X86_64.rawReturn b nested t ∧ DetectLoss.Machine.X86_64.Checked b nested es t ∧
      DetectLoss.Machine.X86_64.count es ≤ DetectLoss.Registered.budget (DetectLoss.Machine.X86_64.buffers b) b.input.x

def detectChildren (rest : Children Cpu) : Children Cpu where
  Log := Sum DetectLoss.Machine.X86_64.History rest.Log
  run k s t := match k with
    | .detect => detectRaw z s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .detect,.inl es => DetectRun z s es t
    | .detect,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.X86_64
