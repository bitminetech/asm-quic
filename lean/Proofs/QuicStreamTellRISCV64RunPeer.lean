import Proofs.QuicStreamTellRISCV64PeerMark
import Proofs.QuicStreamTellRISCV64PeerStore
import Proofs.QuicStreamTellRISCV64PeerCheck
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

def replenishLog (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :=
  peerBumpLog b ++ peerAddLog b ++ peerPickLog b q state ++ peerCheckLog b ++
    (if state.peerMax < peerLimit q state then peerStoreLog b ++ peerMarkLog b else [])

theorem peerBound (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :
    (replenishLog b q state).length ≤ 19 := by
  unfold replenishLog peerPickLog
  repeat' first | split | simp [peerBumpLog,peerAddLog,pickSumLog,pickCapLog,peerCheckLog,peerStoreLog,peerMarkLog]

theorem peerMasked (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :
    replenishLog b q.mask state.mask = replenishLog b q state := rfl

theorem runPeer (e : Loaded l a)
    (act : Active l a s peerPC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : ReleaseReady a.b initial m start q state tx top)
    (small : q.maxStreams ≤ 2^60) (old : state.peerDone ≤ 2^60) (cap : state.peerMax ≤ 2^60) :
    ∃ t, Path engine .linuxRV a.b (replenishLog a.b q state) s t ∧
      Scoped .linuxRV a.b (replenishLog a.b q state) ∧ Active l a t releasePC ∧
      Installed .linuxRV a.b (peerBytes a.b m q state) (bytes a t) (staged a) ∧
      ReleaseReady a.b initial (peerBytes a.b m q state) start q (replenish q state) tx top := by
  have g := e.geometry
  obtain ⟨u,bump,first,stored,count⟩ := peerBump e act bank ok.fields
  have done := ok.bump g
  obtain ⟨v,add,second,afterAdd,sum,bound⟩ := peerAdd (state := state) (q := q) e first stored done.fields.limit count
  obtain ⟨v',pick,eq,third,val⟩ := peerPick (state := state) (q := q) e second small old bound sum
  rw [← eq] at afterAdd
  obtain ⟨w,check,fourth,bk,kept⟩ := peerCheck (state := state) (q := q) e third afterAdd done.fields.peerMax cap val
  have path := ((bump.append add).append pick).append check
  have scope := (((peerBumpScope e).append (peerAddScope e)).append (peerPickScope e q state)).append
    (peerCheckScope e)
  rw [replenishLog,peerBytes]
  by_cases h : state.peerMax < peerLimit q state
  · rw [if_pos h] at fourth
    rw [if_pos h,if_pos h]
    obtain ⟨y,store,last,bs⟩ := peerStore e fourth bk kept
    have update := done.fields.storePeerMax g (peerLimit q state)
    obtain ⟨t,mark,next,result⟩ := peerMark e last bs update
    exact ⟨t,path.append (store.append mark),scope.append ((peerStoreScope e).append (peerMarkScope e)),
      next,result,done.raise g h⟩
  · rw [if_neg h] at fourth
    rw [if_neg h,if_neg h,List.append_nil]
    have eq : replenish q state = incremented state := by
      unfold peerLimit at h
      simp only [replenish,if_neg h]
      rfl
    rw [eq]
    exact ⟨w,path,scope,fourth,bk,done⟩

end Quic.StreamTell.RISCV64
