import Proofs.QuicStreamTellARM64RunData
import Proofs.QuicStreamTellARM64PublishCopy
import Proofs.QuicStreamTellDataList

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

abbrev dataChildren (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) :=
  noticeChildren a inner (copyChildren a rest)

theorem includeCopy (rest : Children Arm64.State) {mv : Move}
    (run : Route engine os.profile a.b (copyChildren a rest) (copyLog a rest mv n) s t) :
    Route engine os.profile a.b (dataChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) (copyLog a rest mv n)) s t := by
  apply run.inject
  intro k log pos
  simp only [copyLog,List.mem_cons,List.not_mem_nil,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

def transferLog (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) (x : Segment)
    (count n : Nat) : List (Observation (dataChildren a inner rest).Log) :=
  (copySetupLog os.profile a.b (actionRecord a.b count)).map Observation.step ++
    injectLog (β := (dataChildren a inner rest).Log) (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))
      (copyLog a rest (dataMove a.b count x) n)

theorem PreparedData.copy (e : Loaded l a) (z : CopyImage a) {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {initial : Bytes} {start : Nat}
    (h : PreparedData a inner (copyChildren a rest) m q state x rs ys s t)
    (lst : PublishedList a.b initial m start q state)
    (front : Front a.b m state) (hx : x ∈ state.queue)
    (enough : 40 ≤ room q state) (positive : 0 < x.data.length) :
    let n := selectedSize q state x
    let dst := dataMemory a.b m q state.count n x
    ∃ v, Route engine os.profile a.b (dataChildren a inner rest)
        (dataLog a inner (copyChildren a rest) x state.count (room q state) rs ys ++
          transferLog a inner rest x state.count n) s v ∧
      Active a v (callOffset .moveData + 4) ∧
      Installed os.profile a.b dst (bytes v.mem) (copySlots a n) ∧
      HeadReg v (BitVec.ofNat 64 x.block) ∧ BlockReg v (blockPtr a.b x) ∧ Selected v n ∧
      PublishedList a.b initial dst start q (takeData state x n) ∧
      (copyEvents a (dataMove a.b state.count x) n).length ≤ 7*n + 9 := by
  intro n dst
  have g := e.geometry
  obtain ⟨pos,fits⟩ := selectedBounds enough positive
  have ready := lst.source.dataReady lst.aligned enough x.data.length
  have span := front.span x hx
  obtain ⟨field,align⟩ := ready.lengthField g
  obtain ⟨u,path,args,installed,head,base⟩ := setupCopy e h.active h.bank h.head h.block
    h.selected h.record field
  obtain ⟨v,run,act,bank,h1,b1,n1,bound⟩ := publishCopy (q := dataMove a.b state.count x)
    e z rest args (ready.transferRoom g span pos fits) installed head base
  exact ⟨v,h.route.append ((Route.block path (copySetupScope e field)).append (includeCopy rest run)),
    act,bank,h1,b1,n1,lst.data g span (front.segments x hx) enough positive,bound⟩

end Quic.StreamTell.ARM64
