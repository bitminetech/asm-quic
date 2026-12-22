import Expected.QuicSendVNMemory
import Expected.QuicActionImages

namespace Quic.SendVN
open Quic.Baseline Quic.Put24.Contract

def Clear (p : Pointers) (l : Layout) (stackFree : Address → Prop) (a : Address) :=
  stackFree a ∧ Outside a (p.node+256) 8 ∧ Outside a l.actions l.extent

structure Slice (allowed : Address → Prop) (a : Address) (n : Nat) : Prop where
  bound : a.toNat + n ≤ 2^64
  allowedAt : ∀ b : Address, a.toNat ≤ b.toNat ∧ b.toNat < a.toNat+n → allowed b

structure Geometry (rd : Words) (p : Pointers) (l : Layout)
    (stackFree valid : Address → Prop) : Prop where
  header : Slice (fun a => Clear p l stackFree a ∧ valid a) p.header 32
  scratch : Slice (fun a => Clear p l stackFree a ∧ valid a) p.scratch 16
  event : Slice (fun a => Clear p l stackFree a ∧ valid a) p.event 56
  dcid : Slice (fun a => Clear p l stackFree a ∧ valid a) l.dcid l.d
  scid : Slice (fun a => Clear p l stackFree a ∧ valid a) l.scid l.s
  node : Slice (fun a => stackFree a ∧ Outside a l.actions l.extent ∧ valid a) p.node 264
  queue : Slice (fun a => stackFree a ∧ Outside a (p.node+256) 8 ∧ valid a) l.actions l.extent
  nodeAlign : p.node.toNat % 8 = 0
  headerAlign : p.header.toNat % 8 = 0
  scratchAlign : p.scratch.toNat % 8 = 0
  eventAlign : p.event.toNat % 8 = 0
  queueAlign : l.actions.toNat % 8 = 0
  dBound : l.d ≤ 20
  sBound : l.s ≤ 20
  used : 24 + l.count ≤ l.extent
  countAlign : l.count % 8 = 0
  queueOffset : rd (l.actions+8) = 24

def ActionLink (os : Profile) (entry call : Address) :=
  ∃ l : Load os, l.actualCall = call ∧ l.actualEntry = entry ∧
    l.linkedEntry = Quic.Action.Registered.linkedEntry os ∧
    l.linkedCall ∈ Quic.Action.Registered.linkedCalls os

end Quic.SendVN
