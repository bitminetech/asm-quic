import Proofs.QuicOnMaxStreamDataRequest
import Expected.QuicPeerStreamExecution

namespace Quic.OnMaxStreamData.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {v : Address} {m n : Bytes}

theorem borrowPublic (h : View b m n) (g : Geometry p b) (r : Resources b n) :
    PeerStream.Registered.Public (borrow h g r) r.peer := by
  have same := h.agree g
  have d := r.peer.input.directory
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · apply List.map_congr_left
    intro i hi
    have fit := d.bounds.slot_fit (d.chain.valid hi)
    exact congrArg (fun val => StreamFind.Slot.mk (BitVec.ofNat 64 i) (BitVec.ofNat 64 val)) (same.read (k := r.peer.layout.base.slot i+32)
      (w := 8) (by unfold Buffers.extent; omega))
  · intro i hi
    have low := d.bounds.root_fit
    have high := d.bounds.extent
    unfold StreamFree.Layout.root at low
    simp only [List.mem_cons,List.not_mem_nil] at hi
    have ok : i ≤ 2184 := by rcases hi with rfl|rfl|rfl|rfl|h0 <;> first | contradiction | decide
    exact same.read (k := r.peer.layout.base.conn+i) (w := 8) (by unfold Buffers.extent; omega)
  · intro i hi
    have fit := d.bounds.slot_fit hi
    exact iff_of_eq (congrArg (· = 0) (same.read (k := r.peer.layout.base.slot i+4)
      (w := 4) (by unfold Buffers.extent; omega)))

def AfterCall (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v, PeerStream.Registered.untouched p b.peer v → n v.toNat = m v.toNat

theorem AfterCall.word (h : AfterCall p b m n) (g : Geometry p b)
    (cell : Cell p b v) (above : (b.fp p).toNat ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) cell.fit (w := 1) hi (by decide)
  rw [← pos]
  apply h
  have stack := offset_in g.stack cell.read hi
  refine ⟨fun hit => g.answerApart List.mem_cons_self _ hit stack,
    fun hit => g.stateApart (by simp) _ hit stack,?_⟩
  intro st
  have low := innerBelow g
  have high : (v + BitVec.ofNat 64 i).toNat <
      (b.peer.stackBase p).toNat + PeerStream.Registered.writable p := st.2
  unfold PeerStream.Registered.Buffers.stack at low
  dsimp only at low
  omega

section
open Quic.PeerStream.Registered (First)

theorem switch {S : Type} {cpu : PeerStream.Registered.Engine S} {d : PeerStream.Registered.Buffers}
    {c f : PeerStream.Registered.Children S} {s t : S} (run : c.run = f.run) (h : PeerStream.Registered.First cpu p d c s t) :
    PeerStream.Registered.First cpu p d f s t := by
  induction h with
  | done ret => exact .done ret
  | more live step _ ih =>
    refine .more live ?_ ih
    cases step with
    | one pc selected fetched => exact .one pc selected fetched
    | child k pc path => exact .child k pc (by rw [← run]; exact path)

end

end Quic.OnMaxStreamData.Registered
