import Expected.QuicCryptoOutMachine
import Proofs.QuicCryptoOutPayload
import Proofs.QuicSegmentAddSpace

namespace Quic.CryptoOut.Input

open Quic.HeapAlloc Quic.HeapAlloc.Carve
open Quic.SegmentAdd (Live Writable rewriteArena allocated_live)
attribute [local irreducible] Input.used Input.queued HeapAlloc.readLE
set_option maxHeartbeats 500000

variable {x : Input}

def provisioned (x : Input) : Bytes := if x.payload = 0 then x.acquired else x.arena

theorem retainsBlocks (v : Valid x) (go : x.Proceed) :
    ∃ h : Heap x.provisioned x.size, h.start = v.heap.start ∧
      (∀ b ∈ v.heap.blocks, b.free = false → b ∈ h.blocks) ∧ Live h x.destination room := by
  unfold provisioned destination
  by_cases empty : x.payload = 0
  · rw [if_pos empty,if_pos empty]
    have nonzero := go.2
    rw [destination,if_pos empty] at nonzero
    cases pick : HeapAlloc.select x.arena (blockBytes v.heap.top) room with
    | none =>
      apply False.elim
      apply nonzero
      simp [allocation,HeapAlloc.result,v.heap.size,pick]
    | some vals =>
      obtain ⟨want,order,base⟩ := vals
      exact ⟨allocate v.heap pick,rfl,fun _ m f => retained v.heap pick m f,allocated_live pick⟩
  · rw [if_neg empty,if_neg empty]
    obtain ⟨b,mem,live,eq,cap,_⟩ := v.layout.existing empty
    exact ⟨v.heap,rfl,fun _ m _ => m,b,mem,live,eq,cap⟩

theorem beforeSend {i : Nat} (miss : ¬ (x.request.slot ≤ i ∧ i < x.request.slot+24)) :
    x.prepared i = x.provisioned i := by
  unfold prepared provisioned
  split
  · unfold reset store Write.apply
    dsimp only
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  · rfl

theorem changes (v : Valid x) (go : x.Proceed) {h : Heap x.provisioned x.size}
    (start : h.start = v.heap.start) (keep : ∀ b ∈ v.heap.blocks, b.free = false → b ∈ h.blocks)
    (dest : Live h x.destination room) (i : Nat)
    (diff : x.answer.state i ≠ x.provisioned i) : Writable h i := by
  have fit := x.enough_iff.mp go.1
  by_cases slot : x.request.slot ≤ i ∧ i < x.request.slot + 24
  · exact .inl ⟨Nat.le_trans v.layout.afterHeader slot.1,
      start.symm ▸ Nat.lt_of_lt_of_le slot.2 v.layout.beforeHeap⟩
  by_cases message : x.destination + x.queued ≤ i ∧ i < x.destination + x.queued + x.request.count
  · exact .inr (dest.owns (by omega) (by omega))
  by_cases tls : x.request.transcript ≤ i ∧ i < x.request.transcript + 8 + TlsAppend.capacity
  · obtain ⟨t,mem,live,base,sz⟩ := v.layout.transcript
    exact .inr ⟨t,keep t mem live,live,by unfold Payload;omega⟩
  apply False.elim
  apply diff
  rw [accepted go]
  change commit _ _ _ _ _ _ i = _
  unfold commit store Write.apply append
  dsimp only
  rw [if_neg (by omega),if_neg message,if_neg (by omega),if_neg (by omega)]
  exact beforeSend slot

theorem sendPointer (v : Valid x) (go : x.Proceed) (sz : x.size ≤ 2^64) :
    readLE x.answer.state x.request.slot 8 = x.destination := by
  rw [accepted go]
  refine Eq.trans ?_ (preparedFields v go sz).1
  apply StreamDropRx.readLE_agree
  intro i hi
  have order := v.layout.beforeHeap
  have lower := (safe v go).after
  have tls := (fields v.layout).2.1
  dsimp only
  unfold commit store Write.apply append
  dsimp only
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem retains (x : Input) (sz : x.size ≤ 2^64) : Registered.Retains x := by
  intro v
  by_cases go : x.Proceed
  · obtain ⟨h,start,keep,dest⟩ := retainsBlocks v go
    let after := rewriteArena h x.answer.state (changes v go start keep dest)
    refine ⟨after,start,?_,keep⟩
    have unchanged : after.start = v.heap.start := start
    refine ⟨v.layout.slotAligned,v.layout.transcriptAligned,v.layout.afterHeader,
      by rw [unchanged];exact v.layout.beforeHeap,?_,?_⟩
    · obtain ⟨t,mem,live,base,sz⟩ := v.layout.transcript
      exact ⟨t,keep t mem live,live,by rw [unchanged];exact base,sz⟩
    · rw [sendPointer v go sz]
      intro _
      obtain ⟨b,mem,live,eq,cap⟩ := dest
      exact ⟨b,mem,live,eq,cap,(safe v go).apart⟩
  · have same : x.answer.state = x.arena := by
      by_cases fit : x.Enough
      · have empty : x.payload = 0 := by
          apply Classical.byContradiction
          intro occupied
          exact go ⟨fit,by rw [destination,if_neg occupied];exact occupied⟩
        have failed : x.allocation.payload = 0 := by
          apply Classical.byContradiction
          intro available
          exact go ⟨fit,by rw [destination,if_pos empty];exact available⟩
        rw [Input.failed fit empty failed]
      · rw [x.reject fit]
    rw [same]
    exact ⟨v.heap,rfl,v.layout,fun _ m _ => m⟩

end Quic.CryptoOut.Input
