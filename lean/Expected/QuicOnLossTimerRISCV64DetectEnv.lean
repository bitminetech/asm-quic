import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicOnLossTimerDetectorText
import Expected.QuicDetectLossRISCV64

noncomputable section
namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered


structure DetectContext (a : Invocation) (s : RAMMachine) (b : DetectLoss.Machine.RISCV64.Invocation) : Prop where
  initial : b.initial = s
  caller : b.caller = a.calls 1
  storage : DetectLoss.Machine.RISCV64.buffers b = detector .linuxRV a.b
  physical : b.physical = a.physical
  footprint : b.footprint = a.footprint

abbrev DetectStable := PlatformFrame

structure DetectLinks (a : Invocation) where
  calls : DetectLoss.Registered.Children (a.calls 1)
  retire : RecordGone.Registered.Children (calls.load .retire)
  inner : RecordGone.RISCV64.Links retire

structure DetectGrant {a : Invocation} (d : DetectLinks a) (b : DetectLoss.Machine.RISCV64.Invocation) where
  space : DetectLoss.Machine.RISCV64.SpaceEnv b d.calls
  lookup : DetectLoss.Machine.RISCV64.RecordEnv b d.calls
  pc : DetectLoss.Machine.RISCV64.PCEnv b d.calls
  image : DetectLoss.Machine.RISCV64.RetireImage b d.calls
  cc : DetectLoss.Machine.RISCV64.CCEnv b d.calls
  grants : ∀ {s v}, DetectLoss.Machine.RISCV64.RetireContext b d.calls s v → DetectLoss.Machine.RISCV64.RetireStable b s →
    DetectLoss.Machine.RISCV64.RetireGrant d.retire d.inner v

def DetectGrant.deploy {a : Invocation} {d : DetectLinks a} {b : DetectLoss.Machine.RISCV64.Invocation} (g : DetectGrant d b) :
    DetectLoss.Machine.RISCV64.Deployment (a.calls 1) b :=
  ⟨d.calls,⟨d.retire,d.inner,g.grants⟩,g.space,g.lookup,g.pc⟩

/-- Loading, platform resources and fixed descendant images. No child execution
    or return property is supplied by the caller. -/
structure DetectEnv (a : Invocation) where
  links : DetectLinks a
  layout : DetectorText .linuxRV a.b
  incoming : ∀ s, DetectStable a s → DetectLoss.Registered.callerBinding (a.calls 1) (detector .linuxRV a.b)
    (mappedRead a.physical s)
  scratch : ∀ r ∈ [.x16,.x17], (a.initial.regs.get? r).isSome
  wrapper : ∀ s, DetectStable a s → DetectLoss.Registered.readsImage (mappedRead a.physical s) (a.calls 1).actualEntry (DetectLoss.Registered.fetchImage .linuxRV)
  protectedText : ∀ v, ((detector .linuxRV a.b).code .linuxRV).Contains v →
    a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ DetectLoss.Registered.rvSites,
    let pc := (a.calls 1).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (DetectLoss.Machine.RISCV64.halfword off) (DetectLoss.Machine.RISCV64.halfword (off + 2))
  grant : ∀ {s b}, DetectContext a s b → DetectStable a s → DetectGrant links b

variable {a : Invocation} (z : DetectEnv a)

def detectRaw (s t : RAMMachine) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    DetectLoss.Machine.RISCV64.rawReturn b (z.grant ctx stable).deploy t

abbrev DetectLog := DetectLoss.Machine.RISCV64.History

def DetectRun (s : RAMMachine) (es : DetectLog) (t : RAMMachine) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    let nested := (z.grant ctx stable).deploy
    DetectLoss.Machine.RISCV64.Ready (a.calls 1) b nested ∧ DetectLoss.Machine.RISCV64.rawReturn b nested t ∧ DetectLoss.Machine.RISCV64.Checked b nested es t ∧
      DetectLoss.Machine.RISCV64.count es ≤ DetectLoss.Registered.budget (DetectLoss.Machine.RISCV64.buffers b) b.input.x

end Quic.OnLossTimer.RISCV64
