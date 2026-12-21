import Proofs.QuicFramesOutRISCV64ThroughApp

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


theorem appOnly (α : Type) (a : Invocation) (es : AppLog) :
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

variable {other : Invocation} {r : Load .linuxRV} {q' : Quic.FramesOut.State} {xs ys : AppLog}

theorem appTraceEqual (e : Loaded l a) (e' : Loaded r other) (z : AppImage a d)
    (buf : a.b = other.b) (pub : a.publicHeader = other.publicHeader)
    (headers : Headers a.b (bytes a a.initial) (bytes other other.initial) a.publicHeader)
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
    cost (appCharge (AppFrames.Registered.charge .linuxRV) charge) (appTrace α a xs) ≤
      1280 + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  have space : (applicationSpaceLog a.b).length = 2 := rfl
  have phase : (applicationPhaseLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have setup : (appSetupLog a.b).length ≤ 17 := Nat.le_of_ble_eq_true rfl
  have move : (appMoveLog a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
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
      change 2 + (_ + (_ + (1 + (AppFrames.Registered.cost (AppFrames.Registered.charge .linuxRV) xs + _)))) ≤ _
      omega

end Quic.FramesOut.RISCV64
