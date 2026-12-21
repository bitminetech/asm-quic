import Proofs.QuicFrameAckPairImages

namespace Quic.FrameAck.Registered.PairCall

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid)
open Quic.Vget (relativeAddress AlignedExtent Apart)
open Quic.V2.Registered (frameSize)

variable {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p}
  {wire : Wire} {i n : Nat}

theorem frameExtent (g : Geometry p b) (fit : i+n ≤ frameSize p) (pos : 0 < n)
    (multiple : i % 8 = 0) : AlignedExtent (relativeAddress (stack p b).base i) n := by
  obtain ⟨hit,addr⟩ := framePart g fit pos
  refine ⟨?_,subvalid g.scratch hit⟩
  have eq := frameAlign g
  have a : p.stack = 8 ∨ p.stack = 0 := by cases p <;> decide
  rw [addr]
  omega

theorem argumentRegions (g : Geometry p b) (wire : Wire) :
    let n := (clipped .extra wire).toNat
    AlignedExtent (b.slot p) n ∧ AlignedExtent (arg p b 16) 8 ∧
    inside (b.scratch p) (b.slot p) n ∧ inside (b.scratch p) (arg p b 16) 8 ∧
    Apart (b.slot p) n (stack p b).base (stack p b).size ∧
    Apart (arg p b 16) 8 (stack p b).base (stack p b).size ∧
    Apart (arg p b 24) 24 (stack p b).base (stack p b).size := by
  have h := layout p b wire
  obtain ⟨cv,ca,cs,_,ci⟩ := h.inputs g (r := ⟨arg p b 16,8⟩) List.mem_cons_self
  obtain ⟨wv,wa,ws,_,wi⟩ := h.inputs g (r := ⟨b.slot p,(clipped .extra wire).toNat⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨⟨wa,wv⟩,⟨ca,cv⟩,wi,ci,regionApart wv (stackValid g) ws,
    regionApart cv (stackValid g) cs,regionApart (outputValid g) (stackValid g)
    (fun v x y => separated g v y x)⟩

theorem distances (linked : l.linkedEntry = (linkMap p).entry)
    (loc : Located l calls b) (bind : Resolved l calls) :
    let r := b.entry + BitVec.ofNat 64 (Call.extra.next p)
    r - b.child .pair = (linkMap p).entry + BitVec.ofNat 64 (Call.extra.next p) - (V2.Linked.sites p).entry ∧
    r - b.child .single = (linkMap p).entry + BitVec.ofNat 64 (Call.extra.next p) - (V2.Linked.sites p).leaf ∧
    b.child .pair - b.child .single = (V2.Linked.sites p).entry - (V2.Linked.sites p).leaf := by
  have eq : b.child .pair = (calls (site p)).actualEntry := Call.extra.target loc
  dsimp only
  rw [loc.entry,l.entryIdentity,linked,eq,(calls _).entryIdentity,
    (bind _).1,(coordinates p).1,← leaf loc bind,V2.Linked.leaf,(bind _).2.2]
  bv_omega

end Quic.FrameAck.Registered.PairCall
