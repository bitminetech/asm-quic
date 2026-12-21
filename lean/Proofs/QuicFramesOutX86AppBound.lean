import Proofs.QuicFramesOutX86ThroughApp

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}


theorem appOnly (α : Type) (a : Invocation os) (es : AppLog) :
    OnlyCalls (fun k => k = .application) (appTrace α a es) := by
  unfold appTrace
  refine OnlyCalls.append (.steps _ _) ?_
  split
  · exact fun _ _ h => False.elim (List.not_mem_nil h)
  refine OnlyCalls.append (.steps _ _) ?_
  split
  · exact fun _ _ h => False.elim (List.not_mem_nil h)
  unfold appBody
  refine OnlyCalls.append (.steps _ _) (OnlyCalls.append ?_ (OnlyCalls.append ?_ (.steps _ _)))
  · intro k x mem; simp at mem
  · intro k x mem; simp at mem; exact mem.1

variable {other : Invocation os} {r : Load os.profile} {q' : Quic.FramesOut.State} {xs ys : AppLog}

theorem appTraceEqual (e : Loaded l a) (e' : Loaded r other) (z : AppImage a d)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (headers : Headers a.b (bytes a.initial.mem) (bytes other.initial.mem) a.publicHeader)
    (same : Same q q') (left : AppSeen a d q xs) (right : AppSeen other d q' ys)
    (α : Type) : appTrace α a xs = appTrace α other ys := by
  unfold AppSeen at left right
  rw [← buf] at right
  have eq : xs = ys := by
    split at left
    next go =>
      rw [if_pos go] at right
      exact AppObserved.equal e e' z buf pub headers same left right
    next skip =>
      rw [if_neg skip] at right
      exact left.trans right.symm
  unfold appTrace appBody
  rw [eq,buf]

theorem AppSeen.bound {α : Type} (h : AppSeen a d q xs) (charge : α → Nat) :
    cost (appCharge (AppFrames.Registered.charge os.profile) charge) (appTrace α a xs) ≤
      1280 + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  have space : (applicationSpaceLog a.b).length = 2 := rfl
  have phase : (applicationPhaseLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have setup : (appSetupLog os.profile a.b).length ≤ 17 := Nat.le_of_ble_eq_true rfl
  have move : (appMoveLog os.profile a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  unfold appTrace
  rw [costAppend,costSteps,space]
  split
  · rw [show cost _ ([] : List (Observation (Sum AppLog α))) = 0 from rfl]
    omega
  next inSpace =>
    rw [costAppend,costSteps]
    split
    · rw [show cost _ ([] : List (Observation (Sum AppLog α))) = 0 from rfl]
      omega
    next inPhase =>
      have go : a.b.space = 2 ∧ a.b.phase = 2 := ⟨Classical.byContradiction inSpace,Classical.byContradiction inPhase⟩
      rw [AppSeen,if_pos go] at h
      have bound := h.bound
      rw [appBody,costAppend,costSteps,costAppend,costAppend,costSteps]
      change 2 + (_ + (_ + (1 + (AppFrames.Registered.cost (AppFrames.Registered.charge os.profile) xs + _)))) ≤ _
      omega

end Quic.FramesOut.X86_64
