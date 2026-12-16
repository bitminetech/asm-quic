import Expected.QuicDiscardSpaceRISCV64Checked
import Proofs.QuicDiscardSpaceRISCV64Mark
import Proofs.QuicDiscardSpaceRISCV64TimerPort
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {z : Deployment l a}

def beforeRecords (a : Invocation) :=
  afterSpace a ++ (markTrace (buffers a) (pn a) ++ [callEvent (buffers a) .records])

def beforeTimer (a : Invocation) := resetTrace a ++ timerSetup (buffers a)

def FreshRun (a : Invocation) (z : Deployment l a) (e : Loaded l a) (t : RAMMachine) : Prop :=
  ∃ b c i j tx rx start es y,
    Steps (buffers a).entry (beforeSpace (buffers a)) a.initial b ∧ SpaceStart a b ∧
    SpaceRun a (z.calls.load .space) b (pnTrace a) c ∧
    Steps (buffers a).entry (beforeRecords a) c i ∧ RecordsStart a i ∧
    RecordRun a z.calls i (recordTrace a z.calls) j ∧
    (recordTrace a z.calls).length ≤ DropSpaceRecords.stepLimit .linuxRV (recordData a z.calls).r ∧
    ∃ next, Transition (topology a.input.heap) (send (arena a a.initial) (req a)) next ∧
    ReleaseRun a z.calls .send j tx (topology a.input.heap) (send (arena a a.initial) (req a)) ∧
    ReleaseRun a z.calls .receive tx rx next (receive (arena a a.initial) (req a)) ∧
    TimerBytes (req a) (arena a rx) (DropSpaceRecords.run (mark (arena a a.initial) (req a))
      (requestBytes (bytes a a.initial) (buffers a))).1 ∧
    Steps (buffers a).entry (beforeTimer a) rx start ∧
    ∃ h : TimerStart a start, View (buffers a) (arena a start) (clear (arena a rx) (req a)) ∧
    TimerResult h e z.timer (clear (arena a rx) (req a)) es y ∧
    Steps (buffers a).entry (returnTrace (buffers a)) y t ∧ Returned a t ∧
    Detailed a.input (requestBytes (bytes a a.initial) (buffers a)) (arena a t)

theorem first_discard (w : Ready l a z) (live : repeated a = false) :
    ∃ t, FreshRun a z w.loaded t := by
  have e := w.loaded
  obtain ⟨b,c,p,boot,entry,lookup,test,current⟩ := through_test e w.present z.space
  rw [if_neg (by simp [live])] at current
  obtain ⟨i,mark,hand⟩ := records_start e current
  obtain ⟨j,records,retired,limit⟩ := hand.retire e w.records live
  obtain ⟨tx,rx,next,step,send,recv,stable,freed,clean⟩ := retired.release_both e w.free live
  obtain ⟨reset,stores,blank⟩ := freed.clear_all e
  obtain ⟨start,setup,h,v⟩ := start_timer e blank
  obtain ⟨es,y,t,result,tail,ret,out⟩ := h.finish e v (h.enter_timer e w.timer)
  exact ⟨t,b,c,i,j,tx,rx,start,es,y,boot,entry,lookup,test.append mark,hand,records,limit,
    next,step,send,recv,stable.trans (TimerBytes.of_same a.input retired.state),stores.append setup,h,v,result,tail,ret,clean.complete out⟩

end Quic.DiscardSpace.Machine.RISCV64
