import Proofs.QuicFramesOutRISCV64AppEntry
import Proofs.QuicFramesOutAppSaved

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}

variable {t : RAMMachine} {es : AppLog}

def AppObserved (a : Invocation) (d : AppMap .linuxRV) (q : Quic.FramesOut.State) (es : AppLog) :=
  ∃ m s t, AtApp a m q s ∧
    ∃ (img : AppFrames.RISCV64.Images (appGuest a d q s) d.writer d.ring)
      (xs : List (AppFrames.Registered.Observation AppFrames.RISCV64.StreamLog)),
      AppFrames.RISCV64.Complete (appGuest a d q s) img xs t ∧
      es = AppFrames.RISCV64.fullLog (appGuest a d q s) d.ring xs

theorem AppObserved.bound (seen : AppObserved a d q es) :
    AppFrames.Registered.cost (AppFrames.Registered.charge .linuxRV) es ≤
      1240 + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  obtain ⟨_,_,_,_,_,_,done,rfl⟩ := seen
  exact done.bound

structure AppEvidence (a : Invocation) (d : AppMap .linuxRV) (q : Quic.FramesOut.State) (s t : RAMMachine) : Prop where
  abi : AppFrames.RISCV64.restores (appGuest a d q s) t
  reply : AppReply .linuxRV a.b q (a.b.entry+850) d.targets
    (bytes a a.initial) (bytes a s) (bytes a t)

theorem AtApp.run (h : AtApp a m q s) (e : Loaded l a) (z : AppImage a d)
    (rest : Children RAMMachine) :
    ∃ es t, Route engine .linuxRV a.b (appChildren a d rest)
      [.nested .application (.inl es)] s t ∧
        AppObserved a d q es ∧ AppEvidence a d q s t := by
  have entry := h.entry e z
  have fixed : DataKeep .linuxRV a.b (bytes a a.initial) (bytes a s) :=
    fun v hv => (h.bank.outside v hv.2.2.2.2).trans (h.data.keep v hv)
  let img := z.nested q s fixed entry
  obtain ⟨xs,t,done,retained⟩ := AppFrames.RISCV64.runForFramesOut entry img
  obtain ⟨raw,checked,unique⟩ := appOccurrence entry done
  refine ⟨AppFrames.RISCV64.fullLog (appGuest a d q s) d.ring xs,t,?_,
    ⟨m,s,t,h,img,xs,done,rfl⟩,done.abi,done.delivered,retained,done.keep,?_⟩
  · exact Route.call .application (Call.application.present .linuxRV) h.pc raw checked unique
  · exact h.data.appExact e.geometry h.bank
      (e.ownership.original e.geometry (fun _ fit => mappedWord fit rfl))

theorem AtApp.result (h : AtApp a m q s) (e : Loaded l a)
    (go : a.b.space = 2 ∧ a.b.phase = 2) (done : AppEvidence a d q s t) :
    let next := afterApp a.b (bytes a a.initial) q
    Installed .linuxRV a.b (bytes a t) (bytes a t) (dataSlots a) ∧
      DataView .linuxRV a.b (bytes a a.initial) (bytes a t) next ∧ FixedGate a.b next.app.gate := by
  have free : appFree .linuxRV (dataSlots a) := by
    simp [appFree,dataSlots,saved,sharedOffset]
  have data := done.reply.data e.geometry h.bank h.data h.unseen go
  exact ⟨done.reply.saved e.geometry h.bank.drop.drop.drop.drop h.data.room free,
    data,done.reply.fixed e.geometry data e.fields (fun _ fit => mappedWord fit rfl)⟩

end Quic.FramesOut.RISCV64
