import Proofs.QuicTPWriteStack
import Expected.QuicTPWriteGrants

namespace Quic.TPWrite.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

structure Bound (l : Load pr) (d : Calls pr) (p : Buffers) : Prop where
  base : p.entry = l.actualEntry
  entry : l.linkedEntry = (linkMap pr).entry
  links : Resolved l d
  located : Located l d p


open Quic.TPInt.Linked (sites)

theorem edgeFacts (p : Profile) (i : Fin 6) :
    (edgeAt p i).site = (callSite p i).edge.site ∧
    (edgeAt p i).dest = (sites (target p)).entry ∧
    (sites (target p)).entry = (callSite p i).entry ∧
    (edgeAt p i).resume = (callSite p i).edge.site + BitVec.ofNat 64 p.callLength ∧
    (edgeAt p i).bytes = (callSite p i).edge.call ∧
    (edgeAt p i).resumeBytes = (callSite p i).edge.resume.take (if p.stack = 8 then 2 else 4) ∧
    (TPInt.Registered.setups (target p))[i.val]? = some (callSite p i).edge.setup := by
  revert i
  cases p <;> decide +kernel

def integerLoad (l : Load pr) (rel : Relocation l) (i : Fin 6) :
    TPInt.Registered.Load (target pr) where
  edge := edgeAt pr i
  selected := List.getElem_mem _
  slide := l.slide
  aligned := by cases pr <;> exact l.pageSlide
  fixedELF := by
    intro fixed
    apply l.elfFixed
    cases pr <;> simp [TPInt.Registered.fixed,target] at fixed ⊢
  relocation := rel

def callOffset (p : Profile) (k : Fin 6) :=
  ((callSite p k).edge.site - (linkMap p).entry).toNat

variable {l : Load pr} {d : Calls pr} {p : Buffers}

theorem Bound.call (h : Bound l d p) (k : Fin 6) :
    (d k).actualCall = p.entry + BitVec.ofNat 64 (callOffset pr k) := by
  rw [(d k).callIdentity,(h.links k).2.1,(h.links k).2.2,h.base,l.entryIdentity,h.entry,
    callOffset,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  bv_omega

theorem Bound.child (h : Bound l d p) (rel : Relocation l) (k : Fin 6) :
    (integerLoad l rel k).base = p.child .integer := by
  have kind : (callSite pr k).kind = .integer := by cases (callSite pr k).kind; rfl
  have he := h.located.child k
  rw [kind,(d k).entryIdentity,(h.links k).1,(h.links k).2.2] at he
  change (sites (target pr)).entry + l.slide = _
  rw [(edgeFacts pr k).2.2.1,he]

theorem Bound.resume (h : Bound l d p) (rel : Relocation l) (k : Fin 6) :
    (integerLoad l rel k).ret = continuation (d k) := by
  change (edgeAt pr k).resume + l.slide = _
  rw [(edgeFacts pr k).2.2.2.1,continuation,(d k).callIdentity,(h.links k).2.1,(h.links k).2.2]
  bv_omega

end Quic.TPWrite.Registered
