import Proofs.QuicFramesOutARM64FinalSpace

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

open Quic.StreamFree.Registered (wordAt)

def afterEmission (α : Type) (a : Invocation os) :=
  (finalRoute α os.profile a.b ++ (clearTrace a.b).map Observation.step) ++
    (exitLog a).map Observation.step

theorem closeReturn (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    {log : List (Observation (Sum SpaceLog rest.Log))}
    (hp : a.b.phase = 3) (ready : ¬ deferClose a.b)
    (run : Route engine os.profile a.b (spaceChildren a rest) log a.initial s)
    (h : Emitted a s 444) :
    ∃ t, Returned a (spaceChildren a rest) (log ++ afterEmission rest.Log a) t := by
  obtain ⟨u,step,done⟩ := lastSpace e z rest h
  obtain ⟨v,update,fin⟩ := clearLast e (spaceChildren a rest) hp ready done
  obtain ⟨t,ret⟩ := completePath e ((run.append step).append update) fin
  refine ⟨t,?_⟩
  rw [afterEmission,← List.append_assoc,← List.append_assoc]
  exact ret

def closePrefix (a : Invocation os) := phaseTrace a ++ choiceLog a.b

theorem enterClose (e : Loaded l a) (c : Children Arm64.State)
    (hp : a.b.phase = 3) (ready : ¬ deferClose a.b) :
    ∃ t, Route engine os.profile a.b c ((closePrefix a).map Observation.step) a.initial t ∧
      Opened a t (choicePc a.b) := by
  obtain ⟨u,first,h⟩ := dispatch e c
  rw [if_pos hp] at h
  obtain ⟨t,next,done⟩ := chooseClose e c h ready
  rw [closePrefix,List.map_append]
  exact ⟨t,.append first next,done⟩

def earlyTrace (α : Type) (a : Invocation os) :=
  ((closePrefix a).map Observation.step ++ (fallbackLog a.b 0).map Observation.step) ++
    afterEmission α a

theorem earlyReturn (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    (hp : a.b.phase = 3) (ready : ¬ deferClose a.b)
    (app : a.b.flags &&& 1024 ≠ 0) (early : a.b.space ≠ 2) :
    ∃ t, Returned a (spaceChildren a rest) (earlyTrace rest.Log a) t ∧
      wordAt (bytes t.mem) a.b.report = 4 ∧
      Quic.StreamRead.snapshot (byteView (bytes t.mem)) a.b.cursor 4 = [28,12,0,0] := by
  obtain ⟨u,first,h⟩ := enterClose e (spaceChildren a rest) hp ready
  obtain ⟨s,next,wrote⟩ := earlyClose e (spaceChildren a rest) h ready app early
  obtain ⟨t,ret⟩ := closeReturn e z rest hp ready (first.append next) wrote
  have pending : a.b.flags &&& 512 ≠ 0 := fun bad => ready (.inl bad)
  have fit : 24 ≤ 1184 - a.b.start := Nat.le_of_not_lt (fun bad => ready (.inr bad))
  have wire : (result a).app.wire = fallback := by
    rw [result,lastResult hp pending fit]
    split <;> exact earlyWire app early
  have report := ret.delivered.report
  have output := ret.delivered.output
  rw [wire] at report output
  exact ⟨t,ret,BitVec.toNat_inj.mp report,output⟩

theorem earlyEqual (α : Type) {d : Invocation os} (same : a.b = d.b) :
    earlyTrace α a = earlyTrace α d := by
  unfold earlyTrace closePrefix phaseTrace startLog afterEmission exitLog
  rw [same]

end Quic.FramesOut.ARM64
