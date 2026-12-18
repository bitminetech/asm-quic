import Proofs.QuicOnStreamWriteQueueFields
import Proofs.QuicStreamResetLocalBridge
import Expected.QuicStreamResetLocalModel

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {b : Buffers} {x : Input} {m n orig : Bytes}
set_option maxHeartbeats 600000
attribute [local irreducible] readLE

noncomputable def resetHeap (v : Valid x) (nz : x.offset ≠ 0) :=
  Classical.choose (v.owner nz)

noncomputable def resetKey (p : Profile) (b : Buffers) (x : Input) (v : Valid x) (nz : x.offset ≠ 0) :
    StreamResetLocal.Registered.Public :=
  let h := resetHeap v nz
  ⟨b.resetBuffers p,x.slot,x.tx,x.rx,x.flags.getLsbD 11,x.flags.getLsbD 8,
    h.start,h.top,(· ∈ h.blocks),h.freeList⟩

open Quic.StreamResetLocal.Registered (streamOf errorOf arena publicKey)
open Quic.StreamResetLocal (flags already Result recordCode recordFlags updated)

structure ResetData (p : Profile) (b : Buffers) (x : Input) (m : Bytes) : Prop where
  valid : Valid x
  nz : x.offset ≠ 0
  size : (b.resetBuffers p).extent = x.extent
  slot : streamOf m (b.resetBuffers p) = x.slot
  code : errorOf m (b.resetBuffers p) = 0
  agree : ∀ i < x.extent, arena m (b.resetBuffers p) i = x.arena i

theorem Agrees.reset (a : Agrees b m x) (nz : x.offset ≠ 0)
    (slot : wordAt m (b.locator p) = x.offset) (code : wordAt m (b.error p) = 0) :
    ResetData p b x m := by
  have read (v : Address) : (wordAt m v).toNat = readLE m v.toNat 8 := by
    rw [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8)]
  refine ⟨a.valid,nz,a.extent,?_,?_,fun i hi => a.state i (by rw [a.extent];exact hi)⟩
  · exact (read _).symm.trans (congrArg BitVec.toNat slot)
  · exact (read _).symm.trans (congrArg BitVec.toNat code)

theorem ResetData.flags (d : ResetData p b x m) :
    StreamResetLocal.flags (arena m (b.resetBuffers p)) x.slot = x.flags := by
  let h := resetHeap d.valid d.nz
  have own : Owner x h := Classical.choose_spec (d.valid.owner d.nz)
  have bound : x.slot + 352 ≤ h.start := own.slot.beforeHeap
  have := h.containsHeap.2
  exact congrArg (BitVec.ofNat 64) (StreamDropRx.view_read d.agree
    (at_ := x.slot + 48) (width := 8) (by omega))

theorem ResetData.input (d : ResetData p b x m) :
    ∃ i : StreamResetLocal.Registered.Input m (b.resetBuffers p),
      publicKey i = resetKey p b x d.valid d.nz := by
  let h := resetHeap d.valid d.nz
  have own : Owner x h := Classical.choose_spec (d.valid.owner d.nz)
  let r := b.resetBuffers p
  have construct (u : StreamResetLocal.Registered.Buffers)
      (size : u.extent = x.extent) (slot : streamOf m u = x.slot)
      (agree : ∀ i < x.extent, arena m u i = x.arena i)
      (same : StreamResetLocal.flags (arena m u) x.slot = x.flags) :
      ∃ i : StreamResetLocal.Registered.Input m u,
        publicKey i = {resetKey p b x d.valid d.nz with buffers := u} := by
    have make (extent stream : Nat) (bytes : Bytes) (len : extent = x.extent)
        (atSlot : stream = x.slot) (v : ∀ i < x.extent, bytes i = x.arena i) :
        ∃ heap : Heap bytes extent, StreamDrop.StreamSlot heap stream ∧
          StreamDrop.Chain heap stream x.tx ∧ StreamDropRx.Chain heap stream x.rx ∧
          heap.start = h.start ∧ heap.top = h.top ∧ heap.blocks = h.blocks ∧ heap.freeList = h.freeList := by
      subst extent stream
      exact ⟨StreamDropRx.viewHeap h v,StreamDropRx.viewSlot v own.slot,
        StreamDrop.viewChain v own.slot own.send,StreamDropRx.viewChain v own.slot own.receive,
        rfl,rfl,rfl,rfl⟩
    obtain ⟨heap,live,send,recv,start,top,blocks,lists⟩ :=
      make u.extent (streamOf m u) (arena m u) size slot agree
    refine ⟨⟨heap,x.tx,x.rx,live,send,recv,own.exclusive⟩,?_⟩
    simp only [publicKey,already,slot,same,start,top,blocks,lists,resetKey,h]
  exact construct r d.size d.slot d.agree d.flags

theorem reset_view {actual final : Bytes}
    (v : ∀ i < x.extent, actual i = x.arena i) (same : flags actual x.slot = x.flags)
    (result : StreamResetLocal.Result x.extent x.slot 0 actual x.tx x.rx final) :
    ∃ out, StreamResetLocal.Result x.extent x.slot 0 x.arena x.tx x.rx out ∧
      ∀ i < x.extent, final i = out i := by
  have bit : already actual x.slot = already x.arena x.slot := congrArg (·.getLsbD 11) same
  unfold StreamResetLocal.Result at *
  rw [bit] at result
  split at result
  · rename_i yes
    simp only [if_pos yes]
    subst final
    exact ⟨_,rfl,StreamDropRx.apply_view v (recordCode x.slot 0)⟩
  · rename_i no
    simp only [if_neg no]
    have wrote : ∀ i < x.extent, updated actual x.slot 0 i = updated x.arena x.slot 0 i := by
      have eq : recordFlags actual x.slot = recordFlags x.arena x.slot := by
        unfold recordFlags
        rw [same];rfl
      unfold updated
      rw [eq]
      exact StreamDropRx.apply_view (StreamDropRx.apply_view v _) _
    obtain ⟨ws,mid,path,fit,tail⟩ := result
    rw [if_pos (StreamResetLocal.completed _ _ _)] at tail
    obtain ⟨rs,second,bound⟩ := tail
    obtain ⟨middle,send,matchSend⟩ := StreamResetLocal.send_view wrote path
    obtain ⟨out,recv,matchRecv⟩ := StreamDrop.receive_view (StreamDrop.clear_view matchSend x.slot) second
    refine ⟨out,⟨ws,middle,send,fit,?_⟩,matchRecv⟩
    rw [if_pos (StreamResetLocal.completed _ _ _)]
    exact ⟨rs,recv,bound⟩

theorem ResetData.outcome (d : ResetData p b x m)
    (i : StreamResetLocal.Registered.Input m (b.resetBuffers p))
    (key : publicKey i = resetKey p b x d.valid d.nz)
    (res : StreamResetLocal.Outcome i.heap (streamOf m (b.resetBuffers p))
      (errorOf m (b.resetBuffers p)) i.tx i.rx (arena n (b.resetBuffers p))) :
    ∃ out, StreamResetLocal.Result x.extent x.slot 0 x.arena x.tx x.rx out ∧
      Mirror b.extent (view n b.state) out := by
  have tx : i.tx = x.tx := congrArg StreamResetLocal.Registered.Public.tx key
  have rx : i.rx = x.rx := congrArg StreamResetLocal.Registered.Public.rx key
  obtain ⟨last,path,agree⟩ := res.reference
  rw [tx,rx,d.slot,d.code,d.size] at path
  obtain ⟨out,proof,eq⟩ := reset_view d.agree d.flags path
  refine ⟨out,proof,fun j hj => (agree j hj).trans (eq j ?_)⟩
  rw [← d.size];exact hj

end Quic.OnStreamWrite.Registered
