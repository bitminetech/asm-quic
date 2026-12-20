import Proofs.QuicStreamFrameDecision
import Expected.QuicStreamFrameARM64Images
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Close

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

abbrev AfterReaderLog := Sum AddLog MarkLog
abbrev AfterPutLog := Sum Quic.Put24.Contract.Public (Sum ReaderLog AfterReaderLog)
abbrev AfterGateLog := Sum PutLog AfterPutLog

noncomputable def schedule (p : Profile) (b : Buffers) (calls : Calls p) (ring : Load p) :
    Decision b → Trace
  | .denied => deferredLog p b (admissionLog AfterGateLog p b ring)
  | .badOffset => invalidReturn p b (allowedLog AfterGateLog p b ring)
  | .noData => deferredLog p b (pendingLog AfterGateLog p b ring)
  | .headerShort _ => smallReturn p b (spaceLog AfterPutLog p b calls ring)
  | .dataShort fit => smallReturn p b (planLog AfterPutLog p b calls ring fit)
  | .tested fit es status =>
    let pre := testedLog AfterReaderLog p b calls ring fit es
    if status = 0 then successLog p b calls fit pre else invalidReturn p b pre

def ResultAt (img : Images a ring) (es : ReaderLog) : Prop :=
  let log := schedule os.profile a.b a.calls ring (choose a.b (bytes a.initial.mem) es)
  Informed (readerModel os) a.b (bytes a.initial.mem) a.publicHeader es ∧
    (∃ t, Complete a (children img) log t) ∧
    cost (nestedCost os.profile List.length) log ≤ 24*a.b.q.arena + 8*a.b.q.count + 600

theorem tested (e : Loaded l a) (img : Images a ring)
    (allowed : admitted a.b.q = true) (fit : representable a.b.q) (data : ¬empty a.b.q)
    (room : minimum a.b.q fit ≤ a.b.q.room) : ∃ es, ResultAt img es := by
  obtain ⟨reach,t,es,route,checked,trace,bound⟩ := throughTest e img.gate img.put img.size
    img.reader (addChildren a (markChildren a)) (addCharge List.length) allowed fit data room
  let pre := testedLog AfterReaderLog os.profile a.b a.calls ring fit es
  have work : cost (nestedCost os.profile List.length) pre + 170 ≤ 24*a.b.q.arena + 8*a.b.q.count + 600 :=
    Nat.le_trans (Nat.add_le_add_right bound _) (budgetReader os.profile a.b fit)
  refine ⟨es,?_⟩
  unfold ResultAt
  rw [choose,if_pos allowed,dif_pos fit,if_neg data,if_neg (Nat.not_lt.mpr reach.2.2.1),
    if_neg (Nat.not_lt.mpr room),schedule]
  dsimp only
  refine ⟨fun _ _ => trace,?_⟩
  by_cases ok : (readerAnswer a.b fit (bytes a.initial.mem)).status.toBitVec = 0
  · rw [if_pos ok]
    rw [ok] at checked
    exact ⟨finishReadSuccess e img route checked reach,Nat.le_trans (successCost os.profile a.b a.calls fit pre) work⟩
  · rw [if_neg ok]
    exact ⟨finishReadFailure e route checked reach ok,Nat.le_trans (invalidCost os.profile a.b pre _)
      (Nat.le_trans (Nat.add_le_add_left (by decide : 20 ≤ 170) _) work)⟩

theorem singleRun (e : Loaded l a) (img : Images a ring) : ∃ es, ResultAt img es := by
  let afterPut := lengthChildren a (readerChildren a (addChildren a (markChildren a)))
  let afterGate := varintChildren a afterPut
  let putCost : AfterPutLog → Nat := lengthCharge os.profile (readerCharge (addCharge List.length))
  let gateCost : AfterGateLog → Nat := varintCharge putCost
  by_cases allowed : admitted a.b.q = true
  case neg =>
    obtain ⟨t,run,bound⟩ := admissionDeferred e img.gate afterGate gateCost (Bool.eq_false_iff.mpr allowed)
    refine ⟨[],?_⟩
    unfold ResultAt
    rw [choose,if_neg allowed]
    exact ⟨fun _ reach => (allowed reach.1).elim,⟨t,run⟩,Nat.le_trans bound (by omega)⟩
  by_cases fit : representable a.b.q
  case neg =>
    obtain ⟨t,run,bound⟩ := offsetRejected e img.gate afterGate gateCost allowed fit
    refine ⟨[],?_⟩
    unfold ResultAt
    rw [choose,if_pos allowed,dif_neg fit]
    exact ⟨fun h _ => (fit h).elim,⟨t,run⟩,Nat.le_trans bound (by omega)⟩
  by_cases data : empty a.b.q
  · obtain ⟨t,run,bound⟩ := emptyDeferred e img.gate afterGate gateCost allowed fit data
    refine ⟨[],?_⟩
    unfold ResultAt
    rw [choose,if_pos allowed,dif_pos fit,if_pos data]
    exact ⟨fun _ reach => ((reachActive reach).1 data).elim,⟨t,run⟩,Nat.le_trans bound (by omega)⟩
  by_cases short : a.b.q.room < overhead a.b.q fit
  · obtain ⟨t,run,bound⟩ := headerTooLarge e img.gate img.put afterPut putCost allowed fit data short
    refine ⟨[],?_⟩
    unfold ResultAt
    rw [choose,if_pos allowed,dif_pos fit,if_neg data,if_pos short]
    exact ⟨fun _ reach => (Nat.not_lt.mpr reach.2.2.1 short).elim,⟨t,run⟩,Nat.le_trans bound (by omega)⟩
  by_cases room : a.b.q.room < minimum a.b.q fit
  · have eq : a.b.q.room = overhead a.b.q fit ∧ 0 < a.b.q.count := by
      unfold minimum at room
      split at room <;> omega
    obtain ⟨t,run,bound⟩ := noPayloadRoom e img.gate img.put afterPut putCost allowed fit data eq.1 eq.2
    refine ⟨[],?_⟩
    unfold ResultAt
    rw [choose,if_pos allowed,dif_pos fit,if_neg data,if_neg short,if_pos room]
    exact ⟨fun _ reach => (Nat.not_lt.mpr (reachActive reach).2 room).elim,⟨t,run⟩,Nat.le_trans bound (by omega)⟩
  exact tested e img allowed fit data (Nat.le_of_not_lt room)

end Quic.StreamFrame.ARM64
