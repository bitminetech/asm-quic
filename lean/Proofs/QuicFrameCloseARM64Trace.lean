import Proofs.QuicFrameCloseARM64Public

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem cost_append (es fs : List Observation) : cost (es ++ fs) = cost es + cost fs := by
  simp [cost]

theorem cost_one (e : Observation) : cost [e] = e.cost := by simp [cost]

theorem cost_nil : cost [] = 0 := rfl

theorem cost_steps (es : List Event) : cost (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,← List.singleton_append,cost_append,cost_one,ih,List.length_cons]
    exact Nat.add_comm _ _

def checks (b : Buffers) (m : Bytes) : Option Bool :=
  (reasonBounds b m).map fun (next,n) => decide (n.toNat ≤ b.stop - next)

def success (b : Buffers) (es : List ConnDrain.Registered.Event) :=
  (acceptLog b).map Observation.step ++ [.drain es] ++
  (afterDrainLog b ++ exitLog b).map Observation.step

def suffix (b : Buffers) (m : Bytes) (es : List ConnDrain.Registered.Event) :=
  (checkStatusLog b).map Observation.step ++
  match checks b m with
  | none => (exitLog b).map Observation.step
  | some ok => (checkLengthLog b).map Observation.step ++
      if ok then success b es else (tooLongLog b ++ exitLog b).map Observation.step

def history (a : Invocation os) (es : List ConnDrain.Registered.Event) :=
  (entryLog a.b).map Observation.step ++ [.decode (decoderTrace a.b os (original a))] ++
    suffix a.b (original a) es

def matchesPlan (a : Invocation os) (es : List ConnDrain.Registered.Event) :=
  if checks a.b (original a) = some true then Scheduled a es else es = []

def predicted (a : Invocation os) (trace : List Observation) :=
  ∃ es, matchesPlan a es ∧ trace = history a es

theorem sameHistory {a b : Invocation os} {xs ys : List Observation}
    (ptr : a.b = b.b) (pub : Public os.profile a.b (original a) (original b))
    (x : predicted a xs) (y : predicted b ys) : xs = ys := by
  obtain ⟨es,ok,rfl⟩ := x
  obtain ⟨fs,ok',rfl⟩ := y
  have step : checks a.b (original a) = checks a.b (original b) := by
    unfold checks
    rw [pub.reason]
  have same : es = fs := by
    unfold matchesPlan at ok ok'
    rw [← ptr,← step] at ok'
    split at ok <;> rename_i test
    · rw [if_pos test] at ok';exact sameSchedule ptr pub ok ok'
    · rw [if_neg test] at ok';exact ok.trans ok'.symm
  have tags : widths a.b os.profile (original a) = widths a.b os.profile (original b) := pub.widths
  unfold history decoderTrace suffix
  rw [← ptr,same,tags,step]

theorem historyCost {es : List ConnDrain.Registered.Event}
    (dec : (decoderTrace a.b os (original a)).length ≤ 320)
    (drain : es.length ≤ 82) : cost (history a es) ≤ 512 := by
  have accept : (acceptLog a.b).length ≤ 12 := by
    unfold acceptLog peerLog
    cases a.b.app <;> simp [markLog,chooseLog,shiftLog,drainLog]
  unfold history suffix
  cases checks a.b (original a) with
  | none =>
    simp only [cost_append,cost_steps,cost_one,Observation.cost]
    have bound : (entryLog a.b).length + (checkStatusLog a.b).length + (exitLog a.b).length ≤ 64 := by
      change 10 + 1 + 5 ≤ 64
      decide
    omega
  | some ok =>
    have bound : (entryLog a.b).length + (checkStatusLog a.b).length + (checkLengthLog a.b).length +
        (tooLongLog a.b).length + (afterDrainLog a.b).length + (exitLog a.b).length ≤ 64 := by
      change 10 + 1 + 6 + 1 + 1 + 5 ≤ 64
      decide
    cases ok <;> simp only [Bool.false_eq_true,if_false,if_true,success,cost_append,cost_steps,cost_one,
      List.length_append,Observation.cost] <;> omega

end Quic.FrameClose.ARM64
