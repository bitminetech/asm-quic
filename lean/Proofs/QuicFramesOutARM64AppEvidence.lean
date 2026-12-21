import Proofs.QuicFramesOutARM64AppEntry
import Proofs.QuicFramesOutAppSaved

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}

variable {t : Arm64.State} {es : AppLog}

def AppObserved (a : Invocation os) (d : AppMap os.profile) (q : Quic.FramesOut.State) (es : AppLog) :=
  ∃ m s t, AtApp a m q s ∧
    ∃ (img : AppFrames.ARM64.Images (appGuest a d q s) d.writer d.ring)
      (xs : List (AppFrames.Registered.Observation AppFrames.ARM64.StreamLog)),
      AppFrames.ARM64.Complete (appGuest a d q s) img xs t ∧
      es = AppFrames.ARM64.fullLog (appGuest a d q s) d.ring xs

theorem AppObserved.bound (seen : AppObserved a d q es) :
    AppFrames.Registered.cost (AppFrames.Registered.charge os.profile) es ≤
      1240 + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  obtain ⟨_,_,_,_,_,_,done,rfl⟩ := seen
  exact done.bound

structure AppEvidence (a : Invocation os) (d : AppMap os.profile) (q : Quic.FramesOut.State) (s t : Arm64.State) : Prop where
  frame : AppFrames.ARM64.Framed (appGuest a d q s) t
  abi : AppFrames.ARM64.restores (appGuest a d q s) t
  reply : AppReply os.profile a.b q (a.b.entry+1020) d.targets
    (bytes a.initial.mem) (bytes s.mem) (bytes t.mem)

theorem AtApp.run (h : AtApp a m q s) (e : Loaded l a) (z : AppImage a d)
    (rest : Children Arm64.State) :
    ∃ es t, Route engine os.profile a.b (appChildren a d rest)
      [.nested .application (.inl es)] s t ∧
        AppObserved a d q es ∧ AppEvidence a d q s t := by
  have entry := h.entry e z
  have fixed : DataKeep os.profile a.b (bytes a.initial.mem) (bytes s.mem) :=
    fun v hv => (h.bank.outside v hv.2.2.2.2).trans (h.data.keep v hv)
  let img := z.nested q s fixed entry
  obtain ⟨xs,t,done,frame,retained⟩ := AppFrames.ARM64.runForFramesOut entry img
  obtain ⟨raw,checked,unique⟩ := appOccurrence entry done
  refine ⟨AppFrames.ARM64.fullLog (appGuest a d q s) d.ring xs,t,?_,
    ⟨m,s,t,h,img,xs,done,rfl⟩,frame,done.abi,done.delivered,retained,done.keep,?_⟩
  · exact Route.call .application (Call.application.present os.profile) (congrArg some h.pc) raw checked unique
  · exact h.data.appExact e.geometry h.bank
      (e.ownership.original e.geometry (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit))

theorem AtApp.result (h : AtApp a m q s) (e : Loaded l a)
    (go : a.b.space = 2 ∧ a.b.phase = 2) (done : AppEvidence a d q s t) :
    let next := afterApp a.b (bytes a.initial.mem) q
    Installed os.profile a.b (bytes t.mem) (bytes t.mem) (dataSlots a) ∧
      DataView os.profile a.b (bytes a.initial.mem) (bytes t.mem) next ∧ FixedGate a.b next.app.gate := by
  have free : appFree os.profile (dataSlots a) := by
    cases os <;> simp [appFree,dataSlots,saved,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile]
  have data := done.reply.data e.geometry h.bank h.data h.unseen go
  exact ⟨done.reply.saved e.geometry h.bank.drop.drop.drop.drop h.data.room free,
    data,done.reply.fixed e.geometry data e.fields (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit)⟩

end Quic.FramesOut.ARM64
