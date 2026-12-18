import Proofs.QuicOnStopSendingQueues
import Expected.QuicOnStopSendingKey

namespace Quic.OnStopSending.Registered

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDrop (viewHeap viewSlot viewChain view_read receiveDone clear_view receive_view)
open Quic.StreamDrop.Registered (stateBytes offsetWord publicKey)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {m child mem actual : Bytes} {p : Profile} {r : Resources b m}

theorem doneUpdate (r : Resources b m) :
    receiveDone (update (resolved r) r.errorCode) (resolved r).offset =
      receiveDone (resolved r).arena (resolved r).offset := by
  let out := resolved r
  let mid := (StreamResetLocal.recordCode out.offset r.errorCode.val).apply
    ((peerCode out.offset r.errorCode.val).apply out.arena)
  have eq := StreamDrop.read_write_eq mid (Write.mk (StreamDrop.flagsField out.offset) 8 (notify r).toNat)
  change readLE (update (resolved r) r.errorCode) (StreamDrop.flagsField (resolved r).offset) 8 =
    (notify r).toNat % 256^8 at eq
  unfold receiveDone
  rw [eq,Nat.mod_eq_of_lt (show (notify r).toNat < 256^8 from (notify r).isLt),BitVec.ofNat_toNat]
  exact notify_done r

theorem doneView (nz : (resolved r).offset ≠ 0)
    (v : ∀ i < b.extent, child i = update (resolved r) r.errorCode i) :
    receiveDone child (resolved r).offset =
      receiveDone (update (resolved r) r.errorCode) (resolved r).offset := by
  have fit := selected_bounds r nz
  unfold receiveDone
  rw [view_read v (at_ := StreamDrop.flagsField (resolved r).offset) (width := 8)
    (by unfold StreamDrop.flagsField; omega)]

theorem returned (o : Owned r) (active : process (resolved r))
    (v : ∀ i < b.extent, child i = update (resolved r) r.errorCode i)
    {h : Heap child b.extent} (same : Same o.heap h)
    (out : StreamDrop.Outcome h (resolved r).offset o.tx o.rx actual) : Outcome r o actual := by
  have done := doneView active.1 v
  constructor
  · obtain ⟨last,⟨ws,mid,path,fit,tail⟩,agree⟩ := out.reference
    obtain ⟨middle,send,matchSend⟩ := StreamResetLocal.send_view v path
    rw [done] at tail
    unfold Result
    simp only [if_neg active.1,active.2,Bool.false_eq_true,if_false]
    split at tail
    next yes =>
      obtain ⟨rs,second,limits⟩ := tail
      obtain ⟨final,recv,matchRecv⟩ := receive_view (clear_view matchSend _) second
      refine ⟨final,⟨ws,middle,send,fit,?_⟩,fun i hi => (agree i hi).trans (matchRecv i hi)⟩
      rw [if_pos yes]; exact ⟨rs,recv,limits⟩
    next no =>
      subst last
      refine ⟨StreamDrop.clear (resolved r).offset middle,⟨ws,middle,send,fit,?_⟩,fun i hi => (agree i hi).trans (clear_view matchSend _ i hi)⟩
      rw [if_neg no]
  · obtain ⟨final,start,top,held⟩ := out.ownership
    refine ⟨final,start.trans same.start,top.trans same.top,?_⟩
    intro off
    rw [held,retired,if_neg active.1,active.2,if_neg (by decide),same.allocation]
    unfold StreamDrop.retired
    rw [done]

theorem grant (g : Geometry p b) (o : Owned r) (active : process (resolved r))
    {args : StreamDrop.Registered.Buffers} (eq : args = b.drop p)
    (v : PeerStream.Registered.Agree b.extent (view mem b.state) (update (resolved r) r.errorCode))
    (word : wordAt mem (b.output+8) = BitVec.ofNat 64 (resolved r).offset) :
    ∃ input : StreamDrop.Registered.Input mem args,
      publicKey input = dropKey p o ∧ input.offsets = o.tx ∧ input.receive = o.rx ∧
      ∀ {last : Bytes}, StreamDrop.Outcome input.heap (offsetWord mem args) input.offsets input.receive last →
        Outcome r o last := by
  subst args
  have w := outputValue (r := r) g active.1 word
  obtain ⟨h,same,q⟩ := changeQueues o active.1
  have agree : ∀ i < b.extent, stateBytes mem (b.drop p) i = update (resolved r) r.errorCode i := v
  let input : StreamDrop.Registered.Input mem (b.drop p) :=
    ⟨viewHeap h agree,o.tx,by rw [w]; exact viewSlot agree q.slot,
      by rw [w]; exact viewChain agree q.slot q.send,o.rx,
      by rw [w]; exact StreamDropRx.viewChain agree q.slot q.pending,o.separate⟩
  refine ⟨input,?_,rfl,rfl,?_⟩
  · simp only [publicKey,input,dropKey,w,doneView active.1 agree,doneUpdate,viewHeap,
      same.start,same.top,same.blocks,same.freeList]
  · intro last out
    rw [w] at out
    exact returned o active agree (h := viewHeap h agree)
      ⟨same.start,same.top,same.blocks,same.freeList⟩ out

end Quic.OnStopSending.Registered
