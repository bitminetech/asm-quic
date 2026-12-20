import Expected.QuicAppFramesX86Images
import Proofs.QuicAppFramesDelivery
import Proofs.QuicAppFramesEmbed
import Proofs.QuicAppFramesX86WalkPair
import Proofs.QuicAppFramesX86Controls
import Proofs.QuicAppFramesX86Report
import Proofs.QuicAppFramesX86Epilogue
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap os.profile}

abbrev Log := ControlLog StreamLog

def embed (v : StreamLog) : Log := .inr (.inr (.inr (.inr v)))

def chargeLog (p : Profile) : Log → Nat := controlCharge (streamCharge p)

theorem embedRoute (img : Images a layout ring) {t : Cpu} {es : List (Observation StreamLog)}
    (run : Route engine os.profile a.b (streamChildren a layout ring) es s t) :
    Route engine os.profile a.b (children img) (es.map (relabel embed)) s t := by
  have only : OnlyCalls (fun k => k = .index ∨ k = .stream) es := by
    apply run.only
    intro k v w h
    cases k <;> first | exact .inl rfl | exact .inr h.1
  exact run.liftCalls (d := children img) embed only
    (by rintro _ (rfl|rfl) _ _ <;> rfl) (by rintro _ (rfl|rfl) _ _ _ h <;> exact h)

def startLog (a : Invocation os) : List Event :=
  firstEvent a.b :: prepareLog os.profile a.b

noncomputable def prefixLog (a : Invocation os) (ring : Load os.profile) : List (Observation Log) :=
  (startLog a).map Observation.step ++
    (controlsLog StreamLog os.profile a.b a.calls ring (readRequest a.b (bytes a.initial.mem)) (startState a.b (bytes a.initial.mem)) ++
      (firstIndexLog os.profile a.b).map Observation.step)

theorem openStreams (e : Loaded l a) (img : Images a layout ring) :
    ∃ (t : Cpu) (m : Bytes),
      Route engine os.profile a.b (children img) (prefixLog a ring) a.initial t ∧
      AtIndex a t m (controlled a.b (bytes a.initial.mem)).wire.length (head a.b.slots) ∧
      DataView os.profile a.b (bytes a.initial.mem) m (controlled a.b (bytes a.initial.mem)) a.b.slots ∧
      cost (chargeLog os.profile) (prefixLog a ring) ≤ 1200 := by
  have g := e.geometry
  have prior : Views (a.initial.mem.readSize .q) (bytes a.initial.mem) := fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok
  obtain ⟨u,r0,active,bank⟩ := prepare e (children img)
  have init : Scheduled a u (guardEntry .done) (startState a.b (bytes a.initial.mem)) :=
    ⟨active,_,bank,ControlView.start g e.fields prior⟩
  obtain ⟨v,r1,⟨ready,m,kept,view⟩,bound⟩ := runControls e img.gate img.put img.record img.mark
    (streamChildren a layout ring) init
  have first : wordAt m (a.b.connection+2184) = head a.b.slots := by
    erw [view.keep.conn g (d := 2184) (by decide) (by decide)]
    exact (prior _ (subvalid g.state (g.connectionRead (i := 2184) (by decide)))).symm.trans e.fields.first
  obtain ⟨t,r2,atIndex⟩ := firstIndex e ready kept.tail first
  refine ⟨t,m,.append r0 (.append r1 (.block r2 (firstIndexScope e))),atIndex,
    ControlView.toData g prior e.fields view,?_⟩
  have h : cost (chargeLog os.profile) (controlsLog StreamLog os.profile a.b a.calls ring
      (readRequest a.b (bytes a.initial.mem)) (startState a.b (bytes a.initial.mem))) ≤ 1160 :=
    bound (streamCharge os.profile)
  have len : (startLog a).length + (firstIndexLog os.profile a.b).length ≤ 40 := Nat.le_of_ble_eq_true rfl
  rw [prefixLog,costAppend,costAppend,costSteps,costSteps]
  omega

end Quic.AppFrames.X86_64
