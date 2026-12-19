import Proofs.QuicTPWriteBinding
import Expected.QuicTPWriteMachine

namespace Quic.TPWrite.Registered.Example

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

def fixed (p : Profile) (entry site : Address) : Load p where
  linkedEntry := entry
  linkedCall := site
  slide := 0
  actualEntry := entry
  actualCall := site
  entryIdentity := by simp
  callIdentity := by simp
  pageSlide := by simp
  elfFixed := fun _ => rfl
  entryNoWrap := by simp
  callNoWrap := by simp
  displacement := entry - site
  linkedTarget := by bv_omega

def incoming (p : Profile) (i : Fin 2) :=
  (linkMap p).incoming[i.val]'(by
    rw [show (linkMap p).incoming.length = 2 by cases p <;> rfl]
    exact i.isLt)

def parent (p : Profile) (i : Fin 2) := fixed p (linkMap p).entry (incoming p i).site
def calls (p : Profile) : Calls p := fun k => fixed p (callSite p k).entry (callSite p k).edge.site

def layout (p : Profile) (i : Fin 2) : Buffers where
  entry := (linkMap p).entry
  config := 0x1000000
  connection := 0x1001000
  answer := 0x1002000
  sp := 0x1004000 + BitVec.ofNat 64 p.stack
  ret := continuation (parent p i)
  child _ := (callSite p 0).entry

def payload (server : Bool) : Input :=
  ⟨0,0,0,0,server,List.replicate 8 0, List.replicate (if server then 20 else 0) 0⟩

def memory (server : Bool) : Bytes := fun j =>
  if j = 0x1001010 then UInt8.ofNat server.toNat
  else if j = 0x10010e8 && server then 20 else 0

theorem inputs (p : Profile) (i : Fin 2) (server : Bool) :
    Inputs (layout p i) (memory server) (payload server) := by
  constructor
  · cases server <;> constructor <;> simp [payload]
  · change readLE (memory server) (0x1000000 + 80) 8 = 0
    cases server <;> decide +kernel
  · change readLE (memory server) (0x1000000 + 104) 8 = 0
    cases server <;> decide +kernel
  · change readLE (memory server) (0x1000000 + 112) 8 = 0
    cases server <;> decide +kernel
  · change readLE (memory server) (0x1000000 + 120) 8 = 0
    cases server <;> decide +kernel
  · change readLE (memory server) (0x1001000 + 16) 8 = server.toNat
    cases server <;> decide +kernel
  · intro j hj
    simp [payload] at hj
    change memory server (0x1001000 + 96 + j) = _
    change _ = (List.replicate 8 (0 : UInt8))[j]
    rw [List.getElem_replicate]
    simp [memory,show 0x1001000+96+j ≠ 0x1001010 by omega,
      show 0x1001000+96+j ≠ 0x10010e8 by omega]
  · intro h
    change server = true at h
    subst server
    change readLE (memory true) (0x1001000 + 232) 8 = 20
    decide +kernel
  · intro j hj
    change memory server (0x1001000 + 240 + j) = _
    simp [memory,payload,show 0x1001000+240+j ≠ 0x1001010 by omega,
      show 0x1001000+240+j ≠ 0x10010e8 by omega]

def apart (r s : Region) := r.base.toNat+r.size ≤ s.base.toNat ∨ s.base.toNat+s.size ≤ r.base.toNat
instance (r s : Region) : Decidable (apart r s) := by unfold apart; infer_instance

theorem disjoint {r s : Region} (h : apart r s) : r.Disjoint s := by
  unfold apart at h
  intro x l d
  unfold Region.Contains at *
  omega

theorem geometry (p : Profile) (i : Fin 2) : Geometry p (layout p i) := by
  let b := layout p i
  have ok : ∀ r ∈ b.regions p, r.base.toNat+r.size ≤ 2^64 := by
    simp only [Buffers.regions,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
    cases p <;> decide +revert +kernel
  have pair : [b.output,b.arena,b.stack p,b.code p].Pairwise apart := by
    cases p <;> decide +revert +kernel
  have borrowed : ∀ r ∈ [b.input,b.record], ∀ w ∈ [b.output,b.arena,b.stack p,b.code p],
      apart r w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    cases p <;> decide +revert +kernel
  refine ⟨by change 0x1002000 + 96 ≤ 2^64; decide,
    by change 0x1000000 % 8 = 0; decide,
    by change 0x1001000 % 8 = 0; decide,
    by change 0x1002000 % 8 = 0; decide,?_,?_,ok,pair.imp (fun h => disjoint h),
    fun r hr w hw => disjoint (borrowed r hr w hw),?_,?_,?_,?_⟩
  · cases p <;> decide +revert +kernel
  · cases p <;> decide +revert +kernel
  · unfold Region.Contains
    revert i
    cases p <;> decide +revert +kernel
  · intro k
    cases k
    revert i
    cases p <;> decide +revert +kernel
  · intro k
    cases k
    unfold Region.Contains
    cases p <;> decide +revert +kernel
  · intro k j _
    cases k
    cases j
    rfl

theorem witness (p : Profile) (i : Fin 2) (server : Bool) :
    Bound (parent p i) (calls p) (layout p i) ∧ Geometry p (layout p i) ∧
    Inputs (layout p i) (memory server) (payload server) ∧
    incoming p i ∈ (linkMap p).incoming := by
  refine ⟨⟨rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,?_⟩⟩,geometry p i,inputs p i server,
    List.getElem_mem _⟩
  intro k
  change (callSite p 0).entry = (callSite p k).entry
  exact (edgeFacts p 0).2.2.1.symm.trans (edgeFacts p k).2.2.1

theorem examples (p : Profile) : Examples p := by
  intro i server
  obtain ⟨h,g,x,_⟩ := witness p i server
  exact ⟨parent p i, calls p, layout p i, memory server, payload server, incoming p i,
    List.getElem?_eq_getElem _, rfl, h.entry, h.links, h.located, g, x, rfl⟩

end Quic.TPWrite.Registered.Example
