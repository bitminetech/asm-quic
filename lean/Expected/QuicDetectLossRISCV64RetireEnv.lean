import Expected.QuicRecordGoneRISCV64Checked
import Expected.QuicDetectLossRISCV64Invocation
import Expected.QuicDetectLossSites
import Expected.QuicDetectLossKids

noncomputable section

namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

variable {l : Load .linuxRV}

structure RetireContext (a : Invocation) (d : Children l) (s : RAMMachine) (b : RecordGone.RISCV64.Invocation) : Prop where
  initial : b.initial = s
  caller : b.caller = d.load .retire
  storage : RecordGone.RISCV64.buffers b = retireBuffers (buffers a) d
  physical : b.physical = a.physical
  footprint : b.footprint = a.footprint

structure RetireImage (a : Invocation) (d : Children l) : Prop where
  installed : Installed .linuxRV (buffers a) ((retireBuffers (buffers a) d).code .linuxRV)
  image : readsImage (mappedRead a.physical a.initial) (d.load .retire).actualEntry
    (RecordGone.Registered.fetchImage .linuxRV)
  protectedCode : ∀ v, ((retireBuffers (buffers a) d).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, CallFrame a s → ∀ off ∈ RecordGone.Registered.rvSites,
    let pc := (d.load .retire).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (RecordGone.RISCV64.halfword off) (RecordGone.RISCV64.halfword (off + 2))

def RetireStable (a : Invocation) (s : RAMMachine) : Prop :=
  CallFrame a s

variable {d : Children l}

structure RetireGrant {k : Load .linuxRV} (u : RecordGone.Registered.Children k) (desc : RecordGone.RISCV64.Links u) (b : RecordGone.RISCV64.Invocation) where
  space : RecordGone.RISCV64.SpaceEnv b u
  ack : RecordGone.RISCV64.AckImage b u
  loss : RecordGone.RISCV64.LossImage b u
  onAck : ∀ {s v}, RecordGone.RISCV64.AckContext b u s v → RecordGone.RISCV64.Stable b s → RecordGone.RISCV64.AckGrant desc v
  onLoss : ∀ {s v}, RecordGone.RISCV64.LossContext b u s v → RecordGone.RISCV64.Stable b s → RecordGone.RISCV64.LossGrant desc v

def RetireGrant.deploy {k : Load .linuxRV} {u : RecordGone.Registered.Children k} {desc : RecordGone.RISCV64.Links u}
    {b : RecordGone.RISCV64.Invocation} (g : RetireGrant u desc b) : RecordGone.RISCV64.Deployment k b :=
  ⟨u,⟨desc,g.onAck,g.onLoss⟩,g.space⟩

/-- One descendant installation for all retirement calls, invariant under
    the detector's permitted state and stack writes. -/
structure RetireEnv (a : Invocation) (d : Children l) where
  links : RecordGone.Registered.Children (d.load .retire)
  descendants : RecordGone.RISCV64.Links links
  grant : ∀ {s b}, RetireContext a d s b → RetireStable a s → RetireGrant links descendants b

variable {a : Invocation} (y : RetireEnv a d)

def retireRaw (s t : RAMMachine) :=
  ∃ b, ∃ ctx : RetireContext a d s b, ∃ stable : RetireStable a s,
    RecordGone.RISCV64.rawReturn b (y.grant ctx stable).deploy t

def RetireRun (s : RAMMachine) (log : RecordGone.RISCV64.History) (t : RAMMachine) :=
  ∃ b, ∃ ctx : RetireContext a d s b, ∃ stable : RetireStable a s,
    let z : RecordGone.RISCV64.Deployment (d.load .retire) b := (y.grant ctx stable).deploy
    RecordGone.RISCV64.Ready (d.load .retire) b z ∧ RecordGone.RISCV64.Checked b z log t ∧
      RecordGone.RISCV64.rawReturn b z t

end Quic.DetectLoss.Machine.RISCV64
