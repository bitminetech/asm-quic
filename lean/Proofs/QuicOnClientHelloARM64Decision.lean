import Proofs.QuicOnClientHelloARM64Accept

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)
open Quic.TPRead (Context)

def groupLog (p : Profile) (b : Buffers) (sent : Bool) (q : Offers) :=
  shareGateLog b ++
    match q.share with
    | none => retryLog p b sent q
    | some key => acceptLog p b key

theorem groupCost (p : Profile) (b : Buffers) (sent : Bool) (q : Offers) :
    (groupLog p b sent q).length ≤ 98 := by
  have small : (shareGateLog b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  rw [groupLog,List.length_append]
  cases q.share with
  | none => exact Nat.le_trans (Nat.add_le_add small (retryCost p b sent q)) (by decide)
  | some k => exact Nat.le_trans (Nat.add_le_add small (acceptCost p b k)) (by decide)

theorem groupRun (e : Loaded l a) (c : Children Arm64.State) {stop : Nat}
    (h : FlagsAt a s 1888 q mark) (params : q.params = some payload)
    (fits : ShareFits stop q.share) :
    ∃ t, Route engine os.profile a.b c
      ((groupLog os.profile a.b (sentRetry a.b (bytes a.initial.mem)) q).map Observation.step) s t ∧
      GroupResult a t mark payload (selectGroup (sentRetry a.b (bytes a.initial.mem)) q) := by
  obtain ⟨u,pre,ready⟩ := shareGate e c h
  rw [groupLog,List.map_append]
  cases live : q.share with
  | none =>
    rw [live] at ready
    obtain ⟨t,tail,done⟩ := retryRun e c ready live params
    exact ⟨t,pre.append tail,done⟩
  | some key =>
    rw [live] at ready
    obtain ⟨t,tail,done⟩ := acceptRun e c ready live params (fits key live).2
    rw [selectGroup,live]
    exact ⟨t,pre.append tail,done⟩

def decisionLog (p : Profile) (b : Buffers) (sent : Bool) (q : Offers) :=
  requiredLog p b q ++
    match required q with
    | .error _ => []
    | .ok _ => groupLog p b sent q

theorem decisionPublic {c d : Context} {q t : Offers} (same : PublicOffers c d q t)
    (p : Profile) (b : Buffers) (sent : Bool) :
    decisionLog p b sent q = decisionLog p b sent t := by
  have groups : groupLog p b sent q = groupLog p b sent t := by cases same;rfl
  have pair := sameRequirements same
  rw [decisionLog,decisionLog,requiredPublic same,groups]
  generalize required q = left at pair ⊢
  generalize required t = right at pair ⊢
  cases pair <;> rfl

theorem decisionCost (p : Profile) (b : Buffers) (sent : Bool) (q : Offers) :
    (decisionLog p b sent q).length ≤ 194 := by
  rw [decisionLog,List.length_append]
  have pre := requiredCost p b q
  cases required q with
  | error _ => simp only [List.length_nil];omega
  | ok _ => exact Nat.add_le_add pre (groupCost p b sent q)

def Decided (a : Invocation os) (s : Arm64.State) (mark : Address) : Except Nat (Selection × Wire) → Prop
  | .error code => Rejected a s code
  | .ok (choice,payload) => Selected a s mark payload choice

theorem decisionRun (e : Loaded l a) (c : Children Arm64.State) {stop : Nat}
    (h : ScanAt a s 1868 q mark) (fits : ShareFits stop q.share) :
    ∃ t, Route engine os.profile a.b c
      ((decisionLog os.profile a.b (sentRetry a.b (bytes a.initial.mem)) q).map Observation.step) s t ∧
      Decided a t mark (decideOffer (sentRetry a.b (bytes a.initial.mem)) q) := by
  obtain ⟨u,pre,done⟩ := requiredRun e c h
  rw [decisionLog,List.map_append,decideRequired]
  cases result : required q with
  | error code =>
    rw [result] at done
    simp only [List.map_nil,List.append_nil]
    exact ⟨u,pre,done⟩
  | ok data =>
    rw [result,Tested] at done
    obtain ⟨t,tail,ready⟩ := groupRun e c done.1 done.2 fits
    refine ⟨t,pre.append tail,?_⟩
    simp only [Bind.bind,Except.bind]
    cases outcome : selectGroup (sentRetry a.b (bytes a.initial.mem)) q <;>
      rw [outcome] at ready <;> exact ready

end Quic.OnClientHello.ARM64
