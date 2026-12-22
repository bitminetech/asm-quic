import Expected.QuicDetectLossRISCV64
import Expected.QuicOnAckDetectLink
import Expected.QuicOnAckRISCV64Platform
import Expected.QuicOnAckRecordCall

noncomputable section
namespace Quic.OnAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

variable {l : Load .linuxRV}

structure DetectContext (a : Invocation) (s : RAMMachine) (b : DetectLoss.Machine.RISCV64.Invocation) : Prop where
  initial : b.initial = s
  caller : b.caller = a.calls (Call.detect.index .linuxRV)
  storage : DetectLoss.Machine.RISCV64.buffers b = detectBuffers .linuxRV a.b
  physical : b.physical = a.physical
  footprint : b.footprint = a.footprint

structure DetectImage (a : Invocation) : Prop where
  installed : residentText .linuxRV a.b ((detectBuffers .linuxRV a.b).code .linuxRV)
  image : readsImage (mappedRead a.physical a.initial) (a.calls (Call.detect.index .linuxRV)).actualEntry
    (DetectLoss.Registered.fetchImage .linuxRV)
  aligned : (a.b.child .detect).toNat % 4 = 0
  executable : ∀ v, ((detectBuffers .linuxRV a.b).code .linuxRV).Contains v → a.executable v
  protectedCode : ∀ v, ((detectBuffers .linuxRV a.b).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ DetectLoss.Registered.rvSites,
    let pc := (a.calls (Call.detect.index .linuxRV)).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules ⟨mappedRead a.physical s,fun _ => True,fun _ => True⟩ s pc (DetectLoss.Machine.RISCV64.halfword off) (DetectLoss.Machine.RISCV64.halfword (off + 2))

def DetectStable (a : Invocation) (s : RAMMachine) : Prop :=
  PlatformFrame a s


structure DetectLinks (a : Invocation) where
  calls : DetectLoss.Registered.Children (a.calls (Call.detect.index .linuxRV))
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
    DetectLoss.Machine.RISCV64.Deployment (a.calls (Call.detect.index .linuxRV)) b :=
  ⟨d.calls,⟨d.retire,d.inner,g.grants⟩,g.space,g.lookup,g.pc⟩

/-- Loading, platform resources and fixed descendant images. No child execution
    or return property is supplied by the caller. -/
structure DetectEnv (a : Invocation) where
  links : DetectLinks a
  grant : ∀ {s b}, DetectContext a s b → DetectStable a s → DetectGrant links b

variable {a : Invocation} (z : DetectEnv a)

def detectRaw (s t : RAMMachine) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    DetectLoss.Machine.RISCV64.rawReturn b (z.grant ctx stable).deploy t

abbrev DetectLog := DetectLoss.Machine.RISCV64.History

def DetectRun (s : RAMMachine) (es : DetectLog) (t : RAMMachine) :=
  ∃ b, ∃ ctx : DetectContext a s b, ∃ stable : DetectStable a s,
    let nested := (z.grant ctx stable).deploy
    DetectLoss.Machine.RISCV64.Ready (a.calls (Call.detect.index .linuxRV)) b nested ∧ DetectLoss.Machine.RISCV64.rawReturn b nested t ∧ DetectLoss.Machine.RISCV64.Checked b nested es t ∧
      DetectLoss.Machine.RISCV64.count es ≤ DetectLoss.Registered.budget (DetectLoss.Machine.RISCV64.buffers b) b.input.x

def detectChildren (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum DetectLoss.Machine.RISCV64.History rest.Log
  run k s t := match k with
    | .detect => detectRaw z s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .detect,.inl es => DetectRun z s es t
    | .detect,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.RISCV64
