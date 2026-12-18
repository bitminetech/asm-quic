import Proofs.QuicPeerStreamBorrow

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {v : Address} {m n orig : Bytes}

def AfterCall (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v, StreamNew.Registered.untouched p (b.inner p) v → n v.toNat = m v.toNat

theorem Geometry.outsideCreate (g : Geometry p b) (h : untouched p b v) :
    StreamNew.Registered.untouched p (b.inner p) v :=
  ⟨h.2.1,fun bad => h.2.2 (submem g.createWrite bad)⟩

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
  refine ⟨fun hit => g.stateApart (by simp) _ hit (offset_in g.stack cell.read hi),?_⟩
  intro st
  have low := innerBelow g
  have high : (v + BitVec.ofNat 64 i).toNat <
      ((b.inner p).stackRead p).base.toNat + ((b.inner p).stackRead p).size := by
    have a : (v + BitVec.ofNat 64 i).toNat <
        ((b.inner p).stackBase p).toNat + StreamNew.Registered.stackWritable p := st.2
    change _ < ((b.inner p).stackBase p).toNat + (StreamNew.Registered.stackWritable p + p.stack)
    omega
  omega

theorem AfterCall.owner (h : AfterCall p b m n) (g : Geometry p b) :
    wordAt n (b.localBase p) = wordAt m (b.localBase p) := by
  have cell := g.cell (Geometry.local_eq b p) (by cases p <;> decide) (by cases p <;> decide)
  apply h.word g cell
  rw [g.locals.2.1]
  omega

end Quic.PeerStream.Registered
