import Proofs.QuicStreamTellARM64Pointers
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

def retainLog (p : Profile) (b : Buffers) (x : Segment) (n : Nat) :=
  shortenLog b x ++ (slideLog b x ++ (pointersLog b x ++
    compactLog p b (compact b x n) (x.data.length-n)))

theorem retainReturn (e : Loaded l a) (c : Children Arm64.State) (act : Active a s partialPC)
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : LengthReg s x)
    (span : BlockSpan a.b x) (lt : n < x.data.length)
    (offset : wordAt m (blockPtr a.b x+8) = BitVec.ofNat 64 x.offset) :
    ∃ w, Route engine os.profile a.b c ((retainLog os.profile a.b x n).map Observation.step) s w ∧
      restores a w ∧ reg w 0 = 0 ∧ Unchanged os.profile a.b (retained a.b m x n) (bytes w.mem) := by
  obtain ⟨u,one,next,after,b1,n1,k1⟩ := shorten e act bank base amount len span lt
  obtain ⟨v,two,move,updated,b2,n2,k2⟩ := slide e next after b1 n1 k1 span offset
  obtain ⟨y,three,ready,held,src,dst,size⟩ := pointers e move updated b2 n2 k2 span
  obtain ⟨w,tail,abi,ret,out⟩ := compactReturn e c (span.compact e.geometry lt) (by omega)
    ready held src dst size
  rw [retainLog,List.map_append,List.map_append,List.map_append]
  exact ⟨w,(Route.block one (shortenScope e span)).append
    ((Route.block two (slideScope e span)).append
      ((Route.block three (pointersScope e span)).append tail)),abi,ret,out⟩

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog}

theorem Delivered.partialReturn (e : Loaded l a)
    (h : Delivered a inner rest initial m start q state x rs ys s t)
    (lst : PublishedList a.b initial m start q state)
    (front : Front a.b m state) (hx : x ∈ state.queue)
    (enough : 40 ≤ room q state) (positive : 0 < x.data.length)
    (lt : selectedSize q state x < x.data.length) :
    let n := selectedSize q state x
    let post := retained a.b (deliveredMemory a.b m q state x) x n
    ∃ w, Route engine os.profile a.b (dataChildren a inner rest)
        (deliveredLog a inner rest x state.count (room q state) rs ys ++
          (retainLog os.profile a.b x n).map Observation.step) s w ∧
      restores a w ∧ reg w 0 = 0 ∧ Unchanged os.profile a.b post (bytes w.mem) ∧
      PublishedList a.b initial post start q (takeData state x n) := by
  intro n post
  have g := e.geometry
  have span := front.span x hx
  have rd := span.field g (d := 8) (by decide)
  have ready := lst.source.dataReady lst.aligned enough x.data.length
  have em := ready.dataFrame g q x (selectedBounds enough positive).1
  have offset : wordAt (deliveredMemory a.b m q state x) (blockPtr a.b x+8) =
      BitVec.ofNat 64 x.offset :=
    (blockAfterCounters g span _ _ _ (d := 8) (by decide)).trans
      ((sameWord g.state rd (em.state g)).trans
        (front.offsetWord g (Installed.start os.profile a.b m) hx))
  have act := h.active
  rw [splitPC,if_pos lt] at act
  obtain ⟨w,path,abi,ret,out⟩ := retainReturn e (dataChildren a inner rest) act
    (h.bank.forget (fun _ hit => List.mem_cons_of_mem _ hit)) h.block h.amount h.length span lt offset
  exact ⟨w,h.route.append path,abi,ret,out,h.list.retain g span lt⟩

theorem retainLogSame {b : Buffers} {y : Segment} (n : Nat)
    (blk : x.block = y.block) (len : x.data.length = y.data.length) :
    retainLog os.profile b x n = retainLog os.profile b y n := by
  unfold retainLog shortenLog slideLog pointersLog compact blockPtr
  rw [blk,len]

end Quic.StreamTell.ARM64
