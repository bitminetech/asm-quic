import Proofs.QuicOnAckSampleEffect
import Proofs.QuicOnAckRISCV64SampleCore

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}

open Quic.StreamFree.Registered (written)
open RTTSample.RISCV64 (before confirmedHandshake cap latest delay now referenceMemory)


def samplerValues (c : RTTSample.RISCV64.Context) : SampleInput :=
  ⟨before c,confirmedHandshake c,cap c,latest c,delay c,now c⟩

theorem AtSample.values (h : AtSample a m slots v w s) (e : Loaded l a) (code : SampleImage a) :
    samplerValues (h.context e code) = sampleInput a.b m v w := by
  exact sampleReads e.geometry h.bank (fun x => mappedBytes (mapping a s) x 8)
    (fun x ok => mappedWord ok rfl)

def SampleMemory (a : Invocation) (s : RAMMachine) (slots : List (Nat × Address)) (t : RAMMachine) (u : Bytes) :=
  ResidentFrame a.footprint s t ∧
    Installed .linuxRV a.b u (bytes a t) slots

theorem estimatePatch (t : RAMMachine) (v w : Address) :
    patchWord t v w = patch t v 8 w := by
  unfold patchWord patch
  rfl

theorem sampleStore (e : Loaded l a) {t : RAMMachine} (h : SampleMemory a s slots t m)
    (d : Address) (ok : EstimateField d) (w : Address) :
    SampleMemory a s slots ((fun s addr v => patchWord s (a.physical (a.b.connection+(addr-a.b.connection))) v) t (a.b.connection+d) w)
      (written m (a.b.connection+d) w) := by
  have g := e.geometry
  have hit := g.estimateHit ok
  have scope : writes .linuxRV a.b (a.b.connection+d) 8 := .inl hit
  have fit := subvalid g.state hit
  have access := estimatorWrite e (d := d) ok
  have addr : a.b.connection+d-a.b.connection = d := by
    rw [BitVec.add_comm,BitVec.add_sub_cancel]
  dsimp only
  rw [addr,estimatePatch]
  refine ⟨resident_trans h.1 (patch_frame e t (a.b.connection+d) 8 w access),h.2.update g hit ?_⟩
  exact store_bytes (s := t) (v := a.b.connection+d) (n := 8) e fit access w

theorem AtSample.writes (h : AtSample a m slots v w s) (e : Loaded l a) (code : SampleImage a) :
    SampleMemory a s slots (RTTSample.writeEstimate (fun s addr v => patchWord s (a.physical (a.b.connection+(addr-a.b.connection))) v) s a.b.connection
      (decide ((before (h.context e code)).first = RTTSample.unset))
      (samplerValues (h.context e code)).result)
      (sampleEffect a.b m v w) := by
  have init : SampleMemory a s slots s m := ⟨resident_refl _ _,h.bank.dropSample⟩
  have effect := estimateLift (fun s addr v => patchWord s (a.physical (a.b.connection+(addr-a.b.connection))) v)
    (SampleMemory a s slots) a.b.connection (fun h => sampleStore e h) init
    (decide ((sampleInput a.b m v w).prior.first = RTTSample.unset)) (sampleInput a.b m v w).result
  unfold sampleEffect
  rw [← h.values e code] at effect
  rw [← h.values e code]
  exact effect

end Quic.OnAck.RISCV64
