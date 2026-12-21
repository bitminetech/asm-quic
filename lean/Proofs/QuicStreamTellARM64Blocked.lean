import Proofs.QuicStreamTellARM64Opening

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

open Arm64
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {mode : OpenMode}

def blockedLog (a : Invocation os) (mode : OpenMode) (rest : Children Arm64.State) (log : RoomLog) :
    List (Observation (Sum RoomLog rest.Log)) :=
  (((openingLog os.profile a.b mode).map Observation.step) ++ decisionLog a .opened rest log) ++
    (finishZeroLog os.profile a.b).map Observation.step

structure BlockedResult (a : Invocation os) (mode : OpenMode) (rest : Children Arm64.State)
    (log : RoomLog) (t : Arm64.State) : Prop where
  checked : CheckedRoom a .opened log
  path : Route engine os.profile a.b (roomChildren a rest) (blockedLog a mode rest log) a.initial t
  first : First engine os.profile a.b (roomChildren a rest) a.initial t
  unique : ∀ u, First engine os.profile a.b (roomChildren a rest) a.initial u → t = u
  returned : restores a t
  status : reg t 0 = 0
  memory : Unchanged os.profile a.b (bytes a.initial.mem) (bytes t.mem)
  referenceEq : reference (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) =
    readState a.b (bytes a.initial.mem) a.queue

theorem runBlocked (e : Loaded l a) (image : RoomImage a) (rest : Children Arm64.State)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) (ok : Opening mode)
    (small : room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) < 40) :
    ∃ log t, BlockedResult a mode rest log t := by
  obtain ⟨log,s,pre,act,bank,seen⟩ := openingDecision e image rest h ok
  rw [checkedPC,if_pos (show room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) < requiredSpace .opened from small)] at act
  obtain ⟨t,last,regs,status,mem⟩ := throughZero e (roomChildren a rest) act bank
  have path := pre.append last
  have stop : engine.pc t = some a.b.ret := congrArg some regs.1
  obtain ⟨first,uniq⟩ := path.complete e.geometry.separate deterministic stop
  exact ⟨log,t,seen,path,first,uniq,regs,status,mem,by rw [entered h ok,if_pos small]⟩

theorem pairBlocked {other : Invocation os} {l' : Load os.profile} (rest : Children Arm64.State)
    (left : Loaded l a) (right : Loaded l' other) (same : a.b = other.b)
    (links : a.calls = other.calls) (z : RoomImage a) (z' : RoomImage other)
    (ok : Opening mode)
    (one : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) (small : room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) < 40)
    (two : OnEntry (readRequest other.b (bytes other.initial.mem)) (readState other.b (bytes other.initial.mem) other.queue) mode) (small' : room (readRequest other.b (bytes other.initial.mem)) (readState other.b (bytes other.initial.mem) other.queue) < 40) :
    ∃ log t u, BlockedResult a mode rest log t ∧ BlockedResult other mode rest log u ∧
      Route engine os.profile other.b (roomChildren other rest) (blockedLog a mode rest log) other.initial u := by
  obtain ⟨log,t,ht⟩ := runBlocked left z rest one ok small
  obtain ⟨log',u,hu⟩ := runBlocked right z' rest two ok small'
  obtain rfl := ht.checked.same hu.checked same links
  refine ⟨_,t,u,ht,hu,?_⟩
  have eq : blockedLog a mode rest log = blockedLog other mode rest log := by
    unfold blockedLog decisionLog queryLog
    rw [same]
    rfl
  rw [eq]
  exact hu.path

end Quic.StreamTell.ARM64
