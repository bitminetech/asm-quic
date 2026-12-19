import Proofs.QuicTPReadStack
import Proofs.QuicTPReadData

namespace Quic.TPRead.Registered.Example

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
def calls (p : Profile) : Calls p := fun k => fixed p (callSite k).entry (callSite k).edge.site


def target (p : Profile) (k : Callee) : Address :=
  (((linkMap p).nested.find? (fun c => c.kind == k)).map Child.entry).getD 0

/-- One successful and one failing extension for each role. -/
def sample (server good : Bool) : Wire :=
  if good then (if server then [15,0] else [15,0,0,0]) else [15]

def layout (p : Profile) (i : Fin 2) (server good : Bool) : Buffers where
  entry := (linkMap p).entry
  connection := 0x1001000
  start := 0x1002000
  stop := 0x1002000 + BitVec.ofNat 64 (sample server good).length
  sp := 0x1004000 + BitVec.ofNat 64 p.stack
  ret := continuation (parent p i)
  child := target p

def memory (server : Bool) : Bytes := fun j =>
  if j = 0x1001010 then UInt8.ofNat server.toNat
  else if j = 0x1002000 then 15
  else 0

def view (m : Bytes) := fun j => m (0x1001000 + j)

theorem valid (server : Bool) : Valid (view (memory server)) := by
  constructor
  · cases server <;> decide +kernel
  · cases server <;> decide +kernel
  · intro; cases server <;> decide +kernel
  · intro _ _; cases server <;> decide +kernel

theorem inputs (server good : Bool) :
    let m := view (memory server)
    (context m).server = server ∧
    octets (memory server) 0x1002000 (sample server good).length = sample server good ∧
    (reference (context m) (state m) (sample server good)).1 = (if good then 0 else 8) := by
  cases server <;> cases good <;> decide +kernel

def apart (r s : Region) := r.base.toNat+r.size ≤ s.base.toNat ∨ s.base.toNat+s.size ≤ r.base.toNat
instance (r s : Region) : Decidable (apart r s) := by unfold apart; infer_instance

theorem disjoint {r s : Region} (h : apart r s) : r.Disjoint s := by
  unfold apart at h
  intro x l d
  unfold Region.Contains at *
  omega


theorem destinations (p : Profile) : ∀ i : Site p,
    target p (callSite i).kind = (callSite i).entry := by
  cases p <;> decide +kernel

theorem geometry (p : Profile) (i : Fin 2) (server good : Bool) :
    Geometry p (layout p i server good) := by
  let b := layout p i server good
  have ok : ∀ r ∈ b.regions p, r.base.toNat+r.size ≤ 2^64 := by
    simp only [Buffers.regions,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
    cases p <;> decide +revert +kernel
  have pair : (b.regions p).Pairwise apart := by
    cases p <;> decide +revert +kernel
  refine ⟨?_,by change 0x1001000 % 8 = 0; decide,?_,?_,ok,
    pair.imp (fun h => disjoint h),?_,?_,?_,?_⟩
  · change (0x1002000#64).toNat ≤ (0x1002000#64 + BitVec.ofNat 64 (sample server good).length).toNat
    cases server <;> cases good <;> decide
  · cases p <;> decide +revert +kernel
  · cases p <;> decide +revert +kernel
  · unfold Region.Contains
    cases p <;> decide +revert +kernel
  · intro k _
    change target p k ≠ continuation (parent p i)
    cases p <;> cases k <;> decide +revert +kernel
  · intro k _
    change ¬ (Region.mk (linkMap p).entry (fetchImage p).length).Contains (target p k)
    unfold Region.Contains
    cases p <;> cases k <;> decide +kernel
  · intro k j _ _
    change target p k = target p j → k = j
    cases p <;> cases k <;> cases j <;> decide +kernel

theorem witness (p : Profile) (i : Fin 2) (server good : Bool) :
    (incoming p i) ∈ (linkMap p).incoming ∧ Resolved (parent p i) (calls p) ∧
    Located (parent p i) (calls p) (layout p i server good) ∧
    Geometry p (layout p i server good) ∧ Valid (view (memory server)) ∧
    (context (view (memory server))).server = server ∧
    octets (memory server) (layout p i server good).start.toNat
      (layout p i server good).input.size = sample server good ∧
    (reference (context (view (memory server))) (state (view (memory server)))
      (sample server good)).1 = (if good then 0 else 8) := by
  have size : (layout p i server good).input.size = (sample server good).length := by
    change (0x1002000#64 + BitVec.ofNat 64 (sample server good).length).toNat -
      (0x1002000#64).toNat = _
    cases server <;> cases good <;> decide
  rw [size]
  exact ⟨List.getElem_mem _,fun _ => ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,destinations p⟩,
    geometry p i server good,valid server,inputs server good⟩

end Quic.TPRead.Registered.Example
