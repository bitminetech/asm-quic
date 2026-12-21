import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellRISCV64ReceiveEntry
import Proofs.QuicStreamTellRISCV64OpenCost
import Proofs.QuicStreamTellRISCV64Blocked
import Proofs.QuicStreamTellRISCV64DeferRun
import Expected.QuicStreamTellRISCV64AllCalls
import Proofs.QuicStreamTellRISCV64RunNotices
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64EntryCost
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

variable {other : Invocation} {log log' : Registered.Trace}

variable {mode : OpenMode}

variable (input : Inputs a.b (bytes a a.initial) a.queue a.tx)

theorem waitForID (e : Loaded l a) (inner : Load .linuxRV) (deps : Dependencies .linuxRV)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) .waitID) :
    Succeeds a inner deps (shape input.heap) .waitID := by
  have deferred : Deferred a.b (bytes a a.initial) a.queue := ⟨h.1,h.2.1,h.2.2⟩
  obtain ⟨t,done⟩ := runDeferred e (allCalls a inner deps) deferred
  refine ⟨_,t,(bytes a a.initial),done.path,?_,?_,?_,?_⟩
  · rw [ArenaEffect,if_neg h.1,if_pos (Or.inl h.2)]
  · rw [fullTrace,if_neg (by decide),if_pos rfl];rfl
  · exact Nat.le_trans (Nat.le_of_eq (deferredCost (allCalls a inner deps) Registered.weight a.b))
      (Nat.le_trans (by decide) (initialBudget a))
  · rw [done.referenceEq]
    exact ⟨input.list e.geometry,done.returned,done.status,done.memory.flagged⟩

theorem noOpenSpace (e : Loaded l a) (z : Images a inner deps)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (opening : Opening mode)
    (small : room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) < 40) :
    Succeeds a inner deps (shape input.heap) mode := by
  obtain ⟨rs,t,done⟩ := runBlocked e z.room (afterRoom a inner deps) h opening small
  obtain ⟨pending,_⟩ := openingConditions h opening
  refine ⟨_,t,(bytes a a.initial),done.path,?_,?_,Nat.le_trans (blockedCost inner deps mode done.checked) (initialBudget a),?_⟩
  · rw [ArenaEffect,if_neg pending,if_pos (Or.inr small)]
  · have notRegular : mode ≠ .ordinary := by rcases opening with rfl|rfl <;> decide
    have notWait : mode ≠ .waitID := by rcases opening with rfl|rfl <;> decide
    rw [fullTrace,if_neg notRegular,if_neg notWait,roomMask,if_pos small]
    exact ⟨rs,done.checked,rfl⟩
  · rw [done.referenceEq]
    exact ⟨input.list e.geometry,done.returned,done.status,done.memory.flagged⟩

theorem alreadyOpen (e : Loaded l a) (z : Images a inner deps)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) .ordinary) :
    Succeeds a inner deps (shape input.heap) .ordinary := by
  obtain ⟨u,path,act,bank,_,eq⟩ := regularEntry e (allCalls a inner deps) h
  obtain ⟨log,t,dst,done⟩ := runFlow e z act bank (input.ready e.geometry) rfl rfl
  refine ⟨_,t,dst,path.append done.route,?_,?_,?_,?_⟩
  · unfold OnEntry at h;rw [ArenaEffect,if_pos h];exact done.changes
  · rw [fullTrace,if_pos rfl];exact ⟨log,done.trace,rfl⟩
  · rw [totalBudget]
    exact costJoin (regularCost a) done.bound
  · rw [eq];exact done.result

end Quic.StreamTell.RISCV64
