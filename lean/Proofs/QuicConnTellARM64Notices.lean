import Proofs.QuicConnTellARM64Opening
import Proofs.QuicConnTellARM64Decision
import Proofs.QuicConnTellCapacity

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

structure NoticeImages (a : Invocation os) : Prop where
  room : RoomImage a
  action : ActionImage a
  handle : ConnImage a
  copy : CopyImage a

abbrev noticeTail (a : Invocation os) (rest : Children Arm64.State) :=
  connChildren a (copyChildren a rest)

abbrev noticeBody (a : Invocation os) (rest : Children Arm64.State) :=
  actionChildren a (noticeTail a rest)

abbrev noticeChildren (a : Invocation os) (rest : Children Arm64.State) :=
  roomChildren a (noticeBody a rest)

variable {j : NoticeSite} {t : Arm64.State} {count n : Nat} {closing : Bool}
    {log : ConnHandleLog} {record : Address}

theorem includeAllocation (rest : Children Arm64.State)
    (run : Route engine os.profile a.b (actionChildren a rest) (allocateLog a j rest count) s t) :
    Route engine os.profile a.b (roomChildren a (actionChildren a rest))
      (injectLog Sum.inr (allocateLog a j rest count)) s t := by
  apply run.inject
  intro k log pos
  simp only [allocateLog,appendLog,List.mem_append,nestedSteps,false_or,or_false,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem includeConn (rest : Children Arm64.State)
    (run : Route engine os.profile a.b (noticeTail a rest)
      (connLog closing a (copyChildren a rest) log) s t) :
    Route engine os.profile a.b (noticeChildren a rest)
      (injectLog (fun x => Sum.inr (Sum.inr x)) (connLog closing a (copyChildren a rest) log)) s t := by
  apply run.inject
  intro k es pos
  simp only [connLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem includeOpening (rest : Children Arm64.State)
    (run : Route engine os.profile a.b (copyChildren a rest) (openingLog a rest record n) s t) :
    Route engine os.profile a.b (noticeChildren a rest)
      (injectLog (fun x => Sum.inr (Sum.inr (Sum.inr x))) (openingLog a rest record n)) s t := by
  apply run.inject
  intro k es pos
  simp only [openingLog,copyLog,List.mem_append,nestedSteps,List.mem_cons,List.not_mem_nil,false_or,or_false] at pos
  rcases pos with (h|h)|(h|h) <;> cases h <;> exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

def allocated (a : Invocation os) (rest : Children Arm64.State) (j : NoticeSite) (count : Nat) :
    List (Observation (noticeChildren a rest).Log) :=
  injectLog Sum.inr (allocateLog a j (noticeTail a rest) count)

def handled (a : Invocation os) (rest : Children Arm64.State) (closing : Bool) (log : ConnHandleLog) :
    List (Observation (noticeChildren a rest).Log) :=
  injectLog (fun x => Sum.inr (Sum.inr x)) (connLog closing a (copyChildren a rest) log)

def filled (a : Invocation os) (rest : Children Arm64.State) (record : Address) (n : Nat) :
    List (Observation (noticeChildren a rest).Log) :=
  injectLog (fun x => Sum.inr (Sum.inr (Sum.inr x))) (openingLog a rest record n)

def publishLog (a : Invocation os) (rest : Children Arm64.State) (j : NoticeSite)
    (count n : Nat) (log : ConnHandleLog) : List (Observation (noticeChildren a rest).Log) :=
  let record := actionRecord a.b count
  let start := allocated a rest j count
  match j with
  | .opened => (start ++ handled a rest false log) ++ filled a rest record n
  | .closed => (start ++ handled a rest true log) ++ (terminalLog a.b record true).map Observation.step
  | .failed => start ++ (terminalLog a.b record false).map Observation.step

def observedHandle (a : Invocation os) (j : NoticeSite) (record : Address) (log : ConnHandleLog) : Prop :=
  match j with
  | .opened => ∃ u v, ConnSeen false a (record+16) u v log
  | .closed => ∃ u v, ConnSeen true a (record+16) u v log
  | .failed => log = []

theorem observedHandle.same {b : Invocation os} {xs ys : ConnHandleLog}
    (one : observedHandle a j record xs) (two : observedHandle b j record ys)
    (same : a.b = b.b) (links : a.calls = b.calls) : xs = ys := by
  cases j
  · obtain ⟨_,_,left⟩ := one
    obtain ⟨_,_,right⟩ := two
    exact left.pair right same links
  · exact Eq.trans one (Eq.symm two)
  · obtain ⟨_,_,left⟩ := one
    obtain ⟨_,_,right⟩ := two
    exact left.pair right same links

def noticeWeight {rest : Children Arm64.State} (w : rest.Log → Nat) (a : Invocation os) :
    (noticeChildren a rest).Log → Nat :=
  Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length w)))

end Quic.ConnTell.ARM64
