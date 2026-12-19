import Proofs.QuicOnLossTimerARM64PeriodEvidence

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)
theorem localWork (e : Loaded load a) : Local a (a.b.work os.profile) := by
  unfold Local
  rw [frame_eq _ os,e.geometry.work_nat,show workOffset os.profile = 96 by cases os <;> rfl]
  omega

theorem localNext (e : Loaded load a) : Local a (a.b.work os.profile + 8) := by
  unfold Local
  rw [frame_eq _ os,e.geometry.next_nat,show workOffset os.profile = 96 by cases os <;> rfl]
  omega

theorem PeriodEvidence.restore (ev : PeriodEvidence a x s t) (e : Loaded load a)
    (h : PeriodStart a x s) (c : Anchored a s) :
    Framed a t ∧ Saved a (bytes t.mem) ∧ View a.b (bytes t.mem) (original a) ∧
      (∀ w, (periodResult a x).2 = some w → wordAt (bytes t.mem) (a.b.work os.profile + 8) = w)
    := by
  have mem := ev.mem
  cases res : (periodResult a x).2 with
  | none =>
    rw [res] at mem
    change t.mem = s.mem at mem

    have f : Framed a t := by unfold Framed;rw [mem];exact h.framed
    rw [mem]
    exact ⟨f,c.bank,c.view,by simp⟩

  | some w =>
    rw [res] at mem

    have stored : t.mem = s.mem.write64 (a.b.work os.profile + 8) w := mem
    obtain ⟨f,eq⟩ := store_at e h.framed (.inr e.geometry.workNext.write) stored

    rw [eq]
    refine ⟨f,c.bank.store e (localNext e) _,c.view.stack e.geometry e.geometry.workNext.read _,?_⟩
    · intro v same
      cases Option.some.inj same
      exact wordWritten _ _ _

structure PeriodBack (a : Invocation os) (x : Address) (s t : State) : Prop where
  ready : Ready a t 252
  keeps : Across s t
  status : reg t 0 = (periodResult a x).1
  result : ∀ w, (periodResult a x).2 = some w → wordAt (bytes t.mem) (a.b.work os.profile + 8) = w

theorem PeriodEvidence.back (ev : PeriodEvidence a x s t) (e : Loaded load a)
    (h : PeriodStart a x s) (c : Anchored a s) : PeriodBack a x s t := by
  obtain ⟨f,bank,view,result⟩ := ev.restore e h c
  refine ⟨⟨⟨⟨ev.pc.trans (by cases os <;> rfl),ev.live,f⟩,?_,bank,?_,?_,?_,?_,?_,?_,?_,?_⟩,view,?_,?_⟩,?_,ev.status,result⟩
  · rw [ev.sp,h.sp,frame_eq _ os]
  · exact (congrArg State.vregs ev.ambient).trans c.vector
  · exact (congrArg State.tpidrEl0 ev.ambient).trans c.thread
  · exact (congrArg State.fpsr ev.ambient).trans c.fpsr
  · exact ⟨(ev.keeps 18 (by decide)).trans c.reserved.1,rfl⟩
  · exact (ev.keeps 25 (by decide)).trans c.x25
  · exact (ev.keeps 26 (by decide)).trans c.x26
  · exact (ev.keeps 27 (by decide)).trans c.x27
  · exact (ev.keeps 28 (by decide)).trans c.x28
  · exact (ev.keeps 24 (by decide)).trans c.state
  · exact (ev.keeps 19 (by decide)).trans c.conn
  · exact ⟨ev.keeps 20 (by decide),ev.keeps 21 (by decide),ev.keeps 22 (by decide),ev.keeps 23 (by decide)⟩


end Quic.OnLossTimer.ARM64
