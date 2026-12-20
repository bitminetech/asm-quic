import Proofs.QuicOnClientHelloInstalled
import Proofs.QuicStreamDropRxWords
import Proofs.QuicOnClientHelloScope

namespace Quic.OnClientHello.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (wordAt subinside subvalid)

variable {p : Profile} {b : Buffers} {m t : Bytes} {d : Nat} {v : Address}
  {slots xs : List (Nat × Address)}

structure Saved (p : Profile) (b : Buffers) (m : Bytes)
    (slots : List (Nat × Address)) : Prop where
  value : ∀ d v, (d,v) ∈ slots → wordAt m (cell p b d) = v

theorem Installed.saved (h : Installed p b m t (xs ++ slots)) : Saved p b t slots :=
  ⟨fun d v mem => h.value d v (List.mem_append_right _ mem)⟩

theorem Saved.tail (h : Saved p b t ((d,v)::slots)) : Saved p b t slots :=
  ⟨fun i w mem => h.value i w (List.mem_cons_of_mem _ mem)⟩

theorem Saved.keep (h : Saved p b m slots)
    (bounds : ∀ i x, (i,x) ∈ slots → i + 8 ≤ frame p) (g : Geometry p b)
    (kept : ∀ v : Address, (b.scratch p).Contains v → t v.toNat = m v.toNat) :
    Saved p b t slots := by
  constructor
  intro i x mem
  rw [← h.value i x mem]
  have fit : inside (b.scratch p) (cell p b i) 8 := g.frameWord (bounds i x mem) (by decide)
  have ok := subvalid g.scratch fit
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro j hj
  have pos : (cell p b i + BitVec.ofNat 64 j).toNat = (cell p b i).toNat + j :=
    Quic.HeapAlloc.Registered.offset_nat ok (d := j) (w := 1) hj (by decide)
  rw [← pos]
  exact kept _ (Quic.HeapAlloc.Registered.offset_in g.scratch fit hj)

theorem Geometry.frameRead (g : Geometry p b) {w : Nat} (fit : d + w ≤ frame p) (pos : 0 < w) :
    inside (b.stack p) (cell p b d) w :=
  subinside (Geometry.scratchStack _ _) (g.frameWord fit pos)

theorem Geometry.frameFit (g : Geometry p b) (fit : d + 8 ≤ frame p) :
    (cell p b d).toNat + 8 ≤ 2^64 :=
  subvalid g.stack (g.frameRead fit (by decide))

theorem Geometry.restoreRead (g : Geometry p b) {off w n : Nat}
    (fetch : off+w ≤ (b.code p).size) (positive : 0 < w)
    (bound : d+n ≤ frame p) (pos : 0 < n) :
    permitted p b ⟨b.entry + BitVec.ofNat 64 off,w,[(.read,cell p b d,n)]⟩ :=
  g.observed fetch positive (singleAccess (x := (.read,cell p b d,n))
    (show reads p b (cell p b d) n from .inr (.inr (.inl (g.frameRead bound pos)))))

theorem restoreSP (p : Profile) (b : Buffers) : cell p b (frame p) = b.sp := by
  unfold cell Buffers.fp
  rw [BitVec.sub_add_cancel]

end Quic.OnClientHello.Registered
