import Proofs.QuicStreamTellARM64Rejoin
import Proofs.QuicStreamTellARM64Delivered
import Proofs.QuicStreamTellDetach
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

def releaseLog (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) (x : Segment)
    (zs : HeapLog) : List (Observation (receiveChildren a inner rest).Log) :=
  (unlinkLog a.b x).map Observation.step ++
    ((freeSetupLog os.profile a.b).map Observation.step ++
      (injectLog (β := (receiveChildren a inner rest).Log)
        (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr z))))) (heapLog a rest zs) ++
        (rejoinLog a.b).map Observation.step))

theorem Delivered.fullBlock (e : Loaded l a) (z : HeapImage a)
    (h : Delivered a inner (heapChildren a rest) initial m start q state x rs ys s t)
    (lst : PublishedList a.b initial m start q state) (span : BlockSpan a.b x)
    (enough : 40 ≤ room q state) (positive : 0 < x.data.length)
    (full : selectedSize q state x = x.data.length)
    (link : HeapAlloc.readLE (localBytes a.b m) x.block 8 = firstBlock xs)
    (heap : Heap (localBytes a.b (detached a.b m q state x xs)) a.b.extent)
    (pick : allocatedBlock heap x.block = some block) :
    ∃ zs w, Route engine os.profile a.b (receiveChildren a inner rest)
        (deliveredLog a inner (heapChildren a rest) x state.count (room q state) rs ys ++
          releaseLog a inner rest x zs) s w ∧
      Active a w receivePC ∧
      Installed os.profile a.b (freedMemory a.b heap x.block) (bytes w.mem) (staged a) ∧
      PublishedList a.b initial (freedMemory a.b heap x.block) start q
        (received state x xs (selectedSize q state x)) ∧
      HeapSeen (Quic.HeapFree.ARM64.registered (heapOS os))
        (heapKey os.profile a.b a.calls heap x.block) zs ∧ zs.length ≤ 2400 := by
  have g := e.geometry
  have act := h.active
  rw [splitPC,full,if_neg (Nat.lt_irrefl _)] at act
  obtain ⟨u,path,next,bank,head⟩ := unlink e act
    (h.bank.forget (fun _ hit => List.mem_cons_of_mem _ hit)) h.head h.block span
    (countedLink g lst span enough positive link)
  obtain ⟨v,args,call,ready,arena,arg⟩ := setupFree e next bank head
  have small : x.block < 2^64 := by
    have := span.fits
    have bound : a.b.arena.toNat + a.b.extent ≤ 2^64 := g.state
    omega
  obtain ⟨zs,y,run,back,after,seen,bound⟩ := publishHeap e z rest call ready arena arg small pick
  obtain ⟨w,jump,loop,same⟩ := rejoin e back
  rw [← same] at after
  have records : PublishedList a.b initial (detached a.b m q state x xs) start q
      (received state x xs (selectedSize q state x)) :=
    h.list.store g (g.streamRead (d := 304) (by decide) (by decide)) _ rfl rfl
  exact ⟨zs,w,h.route.append ((Route.block path (unlinkScope e span)).append
    ((Route.block args (freeSetupScope e)).append
      ((includeHeap rest run).append (.block jump (rejoinScope e))))),
    loop,after,records.release g heap _,seen,bound⟩

theorem releaseLogSame {other : Invocation os} {y : Segment} (zs : HeapLog)
    (same : a.b = other.b) (blk : x.block = y.block) :
    releaseLog a inner rest x zs = releaseLog other inner rest y zs := by
  unfold releaseLog unlinkLog blockPtr heapLog
  rw [same,blk]
  rfl

end Quic.StreamTell.ARM64
