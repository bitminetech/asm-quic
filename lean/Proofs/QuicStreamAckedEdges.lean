import Expected.QuicStreamAckedSites
import Proofs.QuicStreamAckedLoans

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (Interval)
open Quic.RangesAdd.Registered (Linked linkedEdges linkedEntry)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat)
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {pr : Profile} {parent : Load pr} {p : Buffers}
variable {m u : Bytes} {s : Nat} {r : Interval} {xs : List Interval}

theorem edgeFacts (pr : Profile) (k : Site) :
    (k.edge pr).site = (linkMap pr).entry + BitVec.ofNat 64 (k.offset pr) ∧
    (linkMap pr).children[k.index]? = some (k.edge pr,
      (linkMap pr).entry + BitVec.ofNat 64 (k.target pr)) ∧
    k.resume pr < (image pr).length ∧
    0 < (k.window pr).length ∧ k.offset pr + (k.window pr).length ≤ (image pr).length ∧
    ∀ i : Fin (k.window pr).length, (image pr)[k.offset pr+i.val]? = (k.window pr)[i.val]? := by
  cases pr <;> cases k <;> refine ⟨rfl,rfl,?_⟩ <;> decide +kernel

def toAddEdge (e : Edge) : RangesAdd.Registered.Edge := ⟨e.site,e.call,e.next⟩

theorem addRegistered (pr : Profile) (b : Bool) :
    (linkMap pr).entry + BitVec.ofNat 64 ((addSite b).target pr) = linkedEntry pr ∧
    toAddEdge ((addSite b).edge pr) ∈ linkedEdges pr := by
  cases pr <;> cases b <;> simp only [linkedEdges,List.mem_cons,List.mem_nil_iff,or_false] <;>
    first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr (Or.inl rfl)⟩

structure Bound {parent : Load pr} (d : Children parent) (p : Buffers) : Prop where
  entry : parent.linkedEntry = (linkMap pr).entry
  base : p.entry = parent.actualEntry
  valid : (p.code pr).Valid

namespace Bound
variable {d : Children parent} (h : Bound d p)
include h

theorem call (k : Site) : (d.load k).actualCall = p.entry + BitVec.ofNat 64 (k.offset pr) := by
  rw [(d.load k).callIdentity,d.call,d.shared,(edgeFacts pr k).1,h.base,parent.entryIdentity,h.entry]
  bv_omega

theorem dest (k : Site) : (d.load k).actualEntry = p.entry + BitVec.ofNat 64 (k.target pr) := by
  rw [(d.load k).entryIdentity,d.destination,d.shared,h.base,parent.entryIdentity,h.entry]
  bv_omega

theorem ret (k : Site) : continuation (d.load k) = p.entry + BitVec.ofNat 64 (k.resume pr) := by
  rw [continuation,h.call,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

theorem call_nat (k : Site) : (d.load k).actualCall.toNat = p.entry.toNat + k.offset pr := by
  obtain ⟨_,_,_,pos,fit,_⟩ := edgeFacts pr k
  rw [h.call]
  exact offset_nat h.valid fit pos

theorem within (k : Site) : (p.code pr).Contains (continuation (d.load k)) := by
  have lt := (edgeFacts pr k).2.2.1
  rw [h.ret]
  exact Quic.HeapAlloc.Registered.offset_in h.valid
    (show Quic.HeapFree.Registered.inside (p.code pr) p.entry (image pr).length from ⟨Nat.le_refl _,Nat.le_refl _⟩) lt

theorem linked {s : Nat} (b : Bool) (x : Handoff pr p s u m r xs)
    (code : ∀ i (hi : i < (image pr).length), u (p.entry.toNat+i) = (image pr)[i]) :
    Linked pr (d.load (addSite b)) u (addLayout p s (d.load (addSite b))) := by
  let k := addSite b
  obtain ⟨_,_,_,pos,fit,bytes⟩ := edgeFacts pr k
  have v : p.entry.toNat + (image pr).length ≤ 2^64 := h.valid
  have pc := h.call_nat k
  refine ⟨(d.destination _).trans (addRegistered pr b).1,_,(addRegistered pr b).2,d.call _,?_,?_,?_⟩
  · change (d.load k).actualCall.toNat + (k.window pr).length ≤ 2^64
    omega
  · intro a ha hb
    apply x.geometry.codeApart _ (by simp : p.ram ∈ [p.ram,p.input,p.stackRead pr])
      a (x.listInside _ a ha)
    change (d.load k).actualCall.toNat ≤ a.toNat ∧ a.toNat <
      (d.load k).actualCall.toNat + (k.window pr).length at hb
    change p.entry.toNat ≤ a.toNat ∧ a.toNat < p.entry.toNat + (image pr).length
    omega
  · intro i hi
    change i < (k.window pr).length at hi
    have lt : k.offset pr + i < (image pr).length := by omega
    have eq : (image pr)[k.offset pr+i]? = (k.window pr)[i]? := bytes ⟨i,hi⟩
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi] at eq
    change u ((d.load k).actualCall.toNat+i) = (k.window pr)[i]
    rw [pc,Nat.add_assoc,code _ lt]
    exact Option.some.inj eq

end Bound
end Quic.StreamAcked.Registered
