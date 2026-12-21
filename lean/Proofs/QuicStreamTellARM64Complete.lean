import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellARM64ReceiveEntry
import Proofs.QuicStreamTellARM64OpenCost
import Proofs.QuicStreamTellARM64Blocked
import Proofs.QuicStreamTellARM64DeferRun
import Expected.QuicStreamTellARM64AllCalls
import Proofs.QuicStreamTellARM64RunNotices
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64Initial
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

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

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

variable {other : Invocation os} {log log' : Registered.Trace}

variable {mode : OpenMode}

theorem openedTrace {stream : StreamLog} {conn : ConnHandleLog}
    (opening : Opening mode) (enough : 40 ≤ room q state)
    (checked : CheckedRoom a .opened rs)
    (seen : BothSeen a inner (actionRecord a.b state.count) stream conn)
    (h : flowTrace a inner deps q.mask (afterOpen q state).mask tx top log) :
    fullTrace a inner deps q.mask state.mask tx top mode
      (List.append (List.append (openLog a inner (postCalls a deps) mode state.count rs stream conn)
        ((guardLog a.b).map Observation.step)) log) := by
  have notRegular : mode ≠ .ordinary := by rcases opening with rfl|rfl <;> decide
  have notWait : mode ≠ .waitID := by rcases opening with rfl|rfl <;> decide
  rw [fullTrace,if_neg notRegular,if_neg notWait,roomMask,if_neg (Nat.not_lt.mpr enough)]
  rw [maskAfterOpen] at h
  exact ⟨rs,stream,conn,log,checked,seen,h,rfl⟩

variable (input : Inputs a.b (bytes a.initial.mem) a.queue a.tx)

theorem publishAndReceive (e : Loaded l a) (z : Images a inner deps)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) (opening : Opening mode)
    (enough : 40 ≤ room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) :
    Succeeds a inner deps (shape input.heap) mode := by
  obtain ⟨rs,stream,conn,u,pub⟩ := runOpen e z.receive.notice (postCalls a deps) h opening enough
  obtain ⟨v,path,act,bank,_,eq⟩ := pub.receiveEntry e h opening enough
  have ready := (input.ready e.geometry).opened e.geometry enough
  obtain ⟨log,t,dst,done⟩ := runFlow e z act bank ready rfl rfl
  obtain ⟨pending,assigned⟩ := openingConditions h opening
  refine ⟨_,t,dst,path.append done.route,?_,?_,?_,?_⟩
  · rw [ArenaEffect,if_neg pending,if_neg (not_or_intro assigned (Nat.not_lt.mpr enough))]
    have data := (input.source e.geometry).ready input.valid.aligned enough (by decide) (by decide)
    exact ⟨_,openArena (s := (readState a.b (bytes a.initial.mem) a.queue)) e.geometry data _,done.changes⟩
  · exact openedTrace opening enough pub.checked pub.seen done.trace
  · rw [totalBudget]
    exact costJoin (openCost pub) done.bound
  · rw [eq];exact done.result

theorem completeMode (e : Loaded l a) (z : Images a inner deps)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) :
    Succeeds a inner deps (shape input.heap) mode := by
  by_cases ok : Opening mode
  · by_cases small : room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) < 40
    · exact noOpenSpace input e z h ok small
    · exact publishAndReceive input e z h ok (Nat.le_of_not_gt small)
  cases mode with
  | ordinary => exact alreadyOpen input e z h
  | waitID => exact waitForID input e inner deps h
  | assigned => exact False.elim (ok (.inl rfl))
  | peer => exact False.elim (ok (.inr rfl))

theorem complete (e : Loaded l a) (z : Images a inner deps) :
    Succeeds a inner deps (shape input.heap) (openMode (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) :=
  completeMode input e z (selectMode _ _)

end Quic.StreamTell.ARM64
