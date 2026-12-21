import Proofs.QuicConnTellRISCV64Opening
import Proofs.QuicConnTellRISCV64Decision
import Proofs.QuicConnTellCapacity

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

structure NoticeImages (a : Invocation) : Prop where
  room : RoomImage a
  action : ActionImage a
  handle : ConnImage a
  copy : CopyImage a

abbrev noticeTail (a : Invocation) (rest : Children RAMMachine) :=
  connChildren a (copyChildren a rest)

abbrev noticeBody (a : Invocation) (rest : Children RAMMachine) :=
  actionChildren a (noticeTail a rest)

abbrev noticeChildren (a : Invocation) (rest : Children RAMMachine) :=
  roomChildren a (noticeBody a rest)

variable {j : NoticeSite} {t : RAMMachine} {count n : Nat} {closing : Bool}
    {log : ConnHandleLog} {record : Address}

theorem includeAllocation (rest : Children RAMMachine)
    (run : Route engine .linuxRV a.b (actionChildren a rest) (allocateLog a j rest count) s t) :
    Route engine .linuxRV a.b (roomChildren a (actionChildren a rest))
      (injectLog Sum.inr (allocateLog a j rest count)) s t := by
  apply run.inject
  intro k log pos
  simp only [allocateLog,appendLog,List.mem_append,nestedSteps,false_or,or_false,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem includeConn (rest : Children RAMMachine)
    (run : Route engine .linuxRV a.b (noticeTail a rest)
      (connLog closing a (copyChildren a rest) log) s t) :
    Route engine .linuxRV a.b (noticeChildren a rest)
      (injectLog (fun x => Sum.inr (Sum.inr x)) (connLog closing a (copyChildren a rest) log)) s t := by
  apply run.inject
  intro k es pos
  simp only [connLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem includeOpening (rest : Children RAMMachine)
    (run : Route engine .linuxRV a.b (copyChildren a rest) (openingLog a rest record n) s t) :
    Route engine .linuxRV a.b (noticeChildren a rest)
      (injectLog (fun x => Sum.inr (Sum.inr (Sum.inr x))) (openingLog a rest record n)) s t := by
  apply run.inject
  intro k es pos
  simp only [openingLog,copyLog,List.mem_append,nestedSteps,List.mem_cons,List.not_mem_nil,false_or,or_false] at pos
  rcases pos with (h|h)|(h|h) <;> cases h <;> exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

def allocated (a : Invocation) (rest : Children RAMMachine) (j : NoticeSite) (count : Nat) :
    List (Observation (noticeChildren a rest).Log) :=
  injectLog Sum.inr (allocateLog a j (noticeTail a rest) count)

def handled (a : Invocation) (rest : Children RAMMachine) (closing : Bool) (log : ConnHandleLog) :
    List (Observation (noticeChildren a rest).Log) :=
  injectLog (fun x => Sum.inr (Sum.inr x)) (connLog closing a (copyChildren a rest) log)

def filled (a : Invocation) (rest : Children RAMMachine) (record : Address) (n : Nat) :
    List (Observation (noticeChildren a rest).Log) :=
  injectLog (fun x => Sum.inr (Sum.inr (Sum.inr x))) (openingLog a rest record n)

def publishLog (a : Invocation) (rest : Children RAMMachine) (j : NoticeSite)
    (count n : Nat) (log : ConnHandleLog) : List (Observation (noticeChildren a rest).Log) :=
  let record := actionRecord a.b count
  let start := allocated a rest j count
  match j with
  | .opened => (start ++ handled a rest false log) ++ filled a rest record n
  | .closed => (start ++ handled a rest true log) ++ (terminalLog a.b record true).map Observation.step
  | .failed => start ++ (terminalLog a.b record false).map Observation.step

def observedHandle (a : Invocation) (j : NoticeSite) (record : Address) (log : ConnHandleLog) : Prop :=
  match j with
  | .opened => ∃ u v, ConnSeen false a (record+16) u v log
  | .closed => ∃ u v, ConnSeen true a (record+16) u v log
  | .failed => log = []

theorem observedHandle.same {b : Invocation} {xs ys : ConnHandleLog}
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

def noticeWeight {rest : Children RAMMachine} (w : rest.Log → Nat) (a : Invocation) :
    (noticeChildren a rest).Log → Nat :=
  Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length w)))

end Quic.ConnTell.RISCV64
