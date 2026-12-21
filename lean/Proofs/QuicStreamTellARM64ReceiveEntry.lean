import Proofs.QuicStreamTellPublishedList
import Proofs.QuicStreamTellARM64ReceiveGuard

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

open Quic.StreamFree.Registered (wordAt wordWritten)

def receivePC : Nat := 240

def regularLog (p : Profile) (b : Buffers) : List Event :=
  ((firstEvent b :: initLog p b) ++ (prepareLog p b ++ ordinaryLog b)) ++ guardLog b

theorem regularEntry (e : Loaded l a) (c : Children Arm64.State)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) .ordinary) :
    ∃ t, Route engine os.profile a.b c ((regularLog os.profile a.b).map Observation.step) a.initial t ∧
      Active a t receivePC ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      PublishedList a.b (bytes a.initial.mem) (bytes a.initial.mem) (readState a.b (bytes a.initial.mem) a.queue).count (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) ∧
      reference (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) = receive (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) a.queue := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨s,u,beg,body,bank,act⟩ := ordinaryGate e c h
  obtain ⟨t,path,eq,ready⟩ := guardPath e act (bank.flagsWord e.geometry a.queue) h
  refine ⟨t,?_,ready,by rw [eq];exact bank,input.list e.geometry,?_⟩
  · rw [regularLog,List.map_append,List.map_append,List.map_cons]
    exact (beg.append (.block body ((prepareScope e).append (ordinaryScope e)))).append
      (.block path (guardScope e))
  · change flags (readState a.b (bytes a.initial.mem) a.queue) &&& 2 = 0 at h
    rw [reference,if_pos h];rfl

theorem clearedPending (w : Address) : (w &&& ~~~2) &&& 2 = 0 := by
  rw [BitVec.and_assoc,show (~~~(2 : Address)) &&& 2 = 0 by decide]
  exact BitVec.and_zero

theorem Published.receiveEntry {rest : Children Arm64.State} {rs : RoomLog} {xs : StreamLog}
    {ys : ConnHandleLog} {u : Arm64.State}
    (pub : Published a inner rest mode rs xs ys u) (e : Loaded l a)
    (h : OnEntry (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) mode) (ok : Opening mode)
    (enough : 40 ≤ room (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) :
    ∃ t, Route engine os.profile a.b (noticeChildren a inner rest)
      (openLog a inner rest mode (readState a.b (bytes a.initial.mem) a.queue).count rs xs ys ++ (guardLog a.b).map Observation.step) a.initial t ∧
      Active a t receivePC ∧ Installed os.profile a.b (openMemory a) (bytes t.mem) (staged a) ∧
      PublishedList a.b (bytes a.initial.mem) (openMemory a) (readState a.b (bytes a.initial.mem) a.queue).count (readRequest a.b (bytes a.initial.mem)) (afterOpen (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) ∧
      reference (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) = receive (readRequest a.b (bytes a.initial.mem)) (afterOpen (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue)) a.queue := by
  obtain ⟨input⟩ := e.fields
  have g := e.geometry
  have word : wordAt (bytes u.mem) (a.b.stream+48) = flags (readState a.b (bytes a.initial.mem) a.queue) &&& ~~~2 := by
    erw [sameWord g.state (g.streamRead (d := 48) (by decide) (by decide)) (pub.bank.state g)]
    exact wordWritten _ _ _
  obtain ⟨t,path,eq,ready⟩ := guardPath e pub.active word (clearedPending _)
  refine ⟨t,pub.route.append (.block path (guardScope e)),ready,by rw [eq];exact pub.bank,
    (input.list g).opened g enough,?_⟩
  rw [entered h ok,if_neg (Nat.not_lt.mpr enough)]
  rfl

end Quic.StreamTell.ARM64
