import Proofs.QuicStreamTellReservation
import Proofs.QuicStreamTellARM64Both
import Proofs.QuicStreamTellARM64Opening
import Proofs.QuicStreamTellCosts
import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellARM64Allocate

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

variable {inner : Load os.profile} {mode : OpenMode}

abbrev noticeChildren (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) :=
  roomChildren a (actionChildren a (bothChildren a inner rest))

theorem includeAllocation (rest : Children Arm64.State) {t : Arm64.State}
    (run : Route engine os.profile a.b (actionChildren a rest) (allocateLog a j rest count n) s t) :
    Route engine os.profile a.b (roomChildren a (actionChildren a rest))
      (injectLog Sum.inr (allocateLog a j rest count n)) s t := by
  apply run.inject
  intro k log pos
  simp only [allocateLog,appendLog,List.mem_append,nestedSteps,false_or,or_false,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem includeBoth (rest : Children Arm64.State) {t : Arm64.State} {xs : StreamLog} {ys : ConnHandleLog}
    (run : Route engine os.profile a.b (bothChildren a inner rest) (bothLog a inner rest xs ys) s t) :
    Route engine os.profile a.b (noticeChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr x)) (bothLog a inner rest xs ys)) s t := by
  apply run.inject
  intro k log pos
  simp only [bothLog,streamLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at pos
  rcases pos with h|h
  · cases h
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩
  · obtain ⟨_,hx⟩ := nestedInject h
    simp only [connLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at hx
    cases hx
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

def openingCalls (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) (mode : OpenMode)
    (count : Nat) (rs : RoomLog) (xs : StreamLog) (ys : ConnHandleLog) :
    List (Observation (noticeChildren a inner rest).Log) :=
  (((openingLog os.profile a.b mode).map Observation.step ++
      decisionLog a .opened (actionChildren a (bothChildren a inner rest)) rs) ++
    injectLog (β := (noticeChildren a inner rest).Log) Sum.inr
      (allocateLog a .opened (bothChildren a inner rest) count 40)) ++
    injectLog (β := (noticeChildren a inner rest).Log) (fun x => Sum.inr (Sum.inr x))
      (bothLog a inner rest xs ys)

theorem openingHandles (e : Loaded l a) (roomImage : RoomImage a) (image : ActionImage a)
    (streamImage : StreamImage a inner) (connImage : ConnImage a) (rest : Children Arm64.State)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) (ok : Opening mode)
    (enough : 40 ≤ room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) :
    ∃ rs xs ys t, Route engine os.profile a.b (noticeChildren a inner rest)
        (openingCalls a inner rest mode (readState a.b (bytes a.initial.mem) a.queue).count rs xs ys) a.initial t ∧
      Active a t (callOffset .openConn + 4) ∧ RecordPointer .openConn t (actionRecord a.b (readState a.b (bytes a.initial.mem) a.queue).count) ∧
      Installed os.profile a.b (handleFields a.b (bytes a.initial.mem) (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue).count) (bytes t.mem) (staged a) ∧
      CheckedRoom a .opened rs ∧ BothSeen a inner (actionRecord a.b (readState a.b (bytes a.initial.mem) a.queue).count) xs ys ∧
      (actionTrace a NoticeSite.opened.index (readState a.b (bytes a.initial.mem) a.queue).count 40).length ≤ 31 := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨rs,u,first,active,bank,checked⟩ := openingDecision e roomImage
    (actionChildren a (bothChildren a inner rest)) h ok
  have ready := (input.source e.geometry).ready input.valid.aligned enough (by decide) (by decide)
  rw [checkedPC,show requiredSpace .opened = 40 from rfl,if_neg (Nat.not_lt.mpr enough)] at active
  have space : ActionSpace os.profile (staged a) := by
    cases os <;> simp [ActionSpace,staged,initialSlots,saved,actionArg,actionOut,sharedOffset] <;> decide
  obtain ⟨v,alloc,next,ptr,held,bound,_⟩ := allocateNotice (j := .opened) e image
    (bothChildren a inner rest) active bank space ready (by rfl)
  obtain ⟨dst,aligned⟩ := ready.record e.geometry
  obtain ⟨xs,ys,t,both,done,record,result,seen⟩ := publishBoth e streamImage connImage rest
    next ptr ((input.data e.geometry).post e.geometry) held dst aligned
  exact ⟨rs,xs,ys,t,(first.append (includeAllocation _ alloc)).append (includeBoth _ both),
    done,record,result,checked,seen,bound⟩

end Quic.StreamTell.ARM64
