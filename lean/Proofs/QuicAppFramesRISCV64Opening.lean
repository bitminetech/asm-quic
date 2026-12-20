import Expected.QuicAppFramesRISCV64Images
import Proofs.QuicAppFramesDelivery
import Proofs.QuicAppFramesEmbed
import Proofs.QuicAppFramesRISCV64WalkPair
import Proofs.QuicAppFramesRISCV64Controls
import Proofs.QuicAppFramesRISCV64Report
import Proofs.QuicAppFramesRISCV64Epilogue
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap .linuxRV}

abbrev Log := ControlLog StreamLog

def embed (v : StreamLog) : Log := .inr (.inr (.inr (.inr v)))

def chargeLog (p : Profile) : Log → Nat := controlCharge (streamCharge p)

theorem embedRoute (img : Images a layout ring) {t : RAMMachine} {es : List (Observation StreamLog)}
    (run : Route engine .linuxRV a.b (streamChildren a layout ring) es s t) :
    Route engine .linuxRV a.b (children img) (es.map (relabel embed)) s t := by
  have only : OnlyCalls (fun k => k = .index ∨ k = .stream) es := by
    apply run.only
    intro k v w h
    cases k <;> first | exact .inl rfl | exact .inr h.1
  exact run.liftCalls (d := children img) embed only
    (by rintro _ (rfl|rfl) _ _ <;> rfl) (by rintro _ (rfl|rfl) _ _ _ h <;> exact h)

def startLog (a : Invocation) : List Event :=
  observe a.b.entry 0 a.initial :: prepareLog a.b

noncomputable def prefixLog (a : Invocation) (ring : Load .linuxRV) : List (Observation Log) :=
  (startLog a).map Observation.step ++
    (controlsLog StreamLog a.b a.calls ring (readRequest a.b (bytes a a.initial)) (startState a.b (bytes a a.initial)) ++
      (firstIndexLog a.b).map Observation.step)

theorem openStreams (e : Loaded l a) (img : Images a layout ring) :
    ∃ (t : RAMMachine) (m : Bytes),
      Route engine .linuxRV a.b (children img) (prefixLog a ring) a.initial t ∧
      AtIndex l a t m (controlled a.b (bytes a a.initial)).wire.length (head a.b.slots) ∧
      DataView .linuxRV a.b (bytes a a.initial) m (controlled a.b (bytes a a.initial)) a.b.slots ∧
      cost (chargeLog .linuxRV) (prefixLog a ring) ≤ 1200 := by
  have g := e.geometry
  have prior : Views (fun v => mappedBytes (mapping a a.initial) v 8) (bytes a a.initial) := fun _ ok => mappedWord ok rfl
  obtain ⟨u,r0,active,bank⟩ := prepare e (children img)
  have init : Scheduled l a u (guardEntry .done) (startState a.b (bytes a a.initial)) :=
    ⟨active,_,bank,ControlView.start g e.fields prior⟩
  obtain ⟨v,r1,⟨ready,m,kept,view⟩,bound⟩ := runControls e img.gate img.put img.record img.mark
    (streamChildren a layout ring) init
  have first : wordAt m (a.b.connection+2184) = head a.b.slots := by
    erw [view.keep.conn g (d := 2184) (by decide) (by decide)]
    exact (prior _ (subvalid g.state (g.connectionRead (i := 2184) (by decide)))).symm.trans e.fields.first
  obtain ⟨t,r2,atIndex⟩ := firstIndex e ready kept.tail first
  refine ⟨t,m,.append r0 (.append r1 (.block r2 (firstIndexScope e))),atIndex,
    ControlView.toData g prior e.fields view,?_⟩
  have h : cost (chargeLog .linuxRV) (controlsLog StreamLog a.b a.calls ring
      (readRequest a.b (bytes a a.initial)) (startState a.b (bytes a a.initial))) ≤ 1160 :=
    bound (streamCharge .linuxRV)
  have len : (startLog a).length + (firstIndexLog a.b).length ≤ 40 := Nat.le_of_ble_eq_true rfl
  rw [prefixLog,costAppend,costAppend,costSteps,costSteps]
  omega

end Quic.AppFrames.RISCV64
