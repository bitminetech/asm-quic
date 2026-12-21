import Expected.QuicOnAckRISCV64Platform
import Expected.QuicRecordGoneRISCV64Checked
import Proofs.QuicOnAckGoneLink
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

structure GoneContext (a : Invocation) (s : RAMMachine) (b : RecordGone.RISCV64.Invocation) : Prop where
  initial : b.initial = s
  caller : b.caller = a.calls (Call.retire.index .linuxRV)
  storage : RecordGone.RISCV64.buffers b = goneBuffers .linuxRV a.b
  physical : b.physical = a.physical
  footprint : b.footprint = a.footprint

structure GoneImage (a : Invocation) : Prop where
  installed : residentText .linuxRV a.b ((goneBuffers .linuxRV a.b).code .linuxRV)
  image : readsImage (mappedRead a.physical a.initial) (a.calls (Call.retire.index .linuxRV)).actualEntry
    (RecordGone.Registered.fetchImage .linuxRV)
  aligned : (a.b.child .gone).toNat % 4 = 0
  executable : ∀ v, ((goneBuffers .linuxRV a.b).code .linuxRV).Contains v → a.executable v
  protectedCode : ∀ v, ((goneBuffers .linuxRV a.b).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ RecordGone.Registered.rvSites,
    let pc := (a.calls (Call.retire.index .linuxRV)).actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules ⟨mappedRead a.physical s,fun _ => True,fun _ => True⟩ s pc (RecordGone.RISCV64.halfword off) (RecordGone.RISCV64.halfword (off + 2))

def GoneStable (a : Invocation) (s : RAMMachine) : Prop :=
  PlatformFrame a s


structure GoneGrant {k : Load .linuxRV} (u : RecordGone.Registered.Children k) (desc : RecordGone.RISCV64.Links u) (b : RecordGone.RISCV64.Invocation) where
  space : RecordGone.RISCV64.SpaceEnv b u
  ack : RecordGone.RISCV64.AckImage b u
  loss : RecordGone.RISCV64.LossImage b u
  onAck : ∀ {s v}, RecordGone.RISCV64.AckContext b u s v → RecordGone.RISCV64.Stable b s → RecordGone.RISCV64.AckGrant desc v
  onLoss : ∀ {s v}, RecordGone.RISCV64.LossContext b u s v → RecordGone.RISCV64.Stable b s → RecordGone.RISCV64.LossGrant desc v

def GoneGrant.deploy {k : Load .linuxRV} {u : RecordGone.Registered.Children k} {desc : RecordGone.RISCV64.Links u}
    {b : RecordGone.RISCV64.Invocation} (g : GoneGrant u desc b) : RecordGone.RISCV64.Deployment k b :=
  ⟨u,⟨desc,g.onAck,g.onLoss⟩,g.space⟩

/-- One descendant installation for all retirement calls, invariant under
    the ACK routine's permitted state and stack writes. -/
structure GoneEnv (a : Invocation) where
  links : RecordGone.Registered.Children (a.calls (Call.retire.index .linuxRV))
  descendants : RecordGone.RISCV64.Links links
  grant : ∀ {s b}, GoneContext a s b → GoneStable a s → GoneGrant links descendants b

variable {a : Invocation} (y : GoneEnv a)

def goneRaw (s t : RAMMachine) :=
  ∃ b, ∃ ctx : GoneContext a s b, ∃ stable : GoneStable a s,
    RecordGone.RISCV64.rawReturn b (y.grant ctx stable).deploy t

def GoneRun (s : RAMMachine) (log : RecordGone.RISCV64.History) (t : RAMMachine) :=
  ∃ b, ∃ ctx : GoneContext a s b, ∃ stable : GoneStable a s,
    let z : RecordGone.RISCV64.Deployment (a.calls (Call.retire.index .linuxRV)) b := (y.grant ctx stable).deploy
    RecordGone.RISCV64.Ready (a.calls (Call.retire.index .linuxRV)) b z ∧ RecordGone.RISCV64.Checked b z log t ∧
      RecordGone.RISCV64.rawReturn b z t

def goneChildren (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum RecordGone.RISCV64.History rest.Log
  run k s t := match k with
    | .gone => goneRaw y s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .gone,.inl es => GoneRun y s es t
    | .gone,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.RISCV64
