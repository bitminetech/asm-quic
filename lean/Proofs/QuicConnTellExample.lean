import Expected.QuicConnTellData
import Proofs.QuicTPReadWitness

namespace Quic.ConnTell.Registered.Example

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered.Example (fixed apart disjoint)

set_option maxRecDepth 30000
set_option maxHeartbeats 26000000

def incoming (p : Profile) :=
  (linkMap p).incoming[0]'(by cases p <;> decide)

def parent (p : Profile) := fixed p (linkMap p).entry (incoming p).site
def calls (p : Profile) : Calls p := fun k => fixed p (callSite k).entry (callSite k).edge.site

def target (p : Profile) (k : Callee) : Address :=
  (((linkMap p).nested.find? (fun c => c.kind == k)).map Child.entry).getD 0

def layout (p : Profile) : Buffers where
  entry := (linkMap p).entry
  arena := 0x1000000
  request := 0x1003000
  actions := 0x1004000
  reserve := 0x1005000
  layout := ⟨1,1,0⟩
  extent := 8256
  capacity := 240
  sp := 0x1100000 + BitVec.ofNat 64 p.stack
  ret := continuation (parent p)
  child := target p

theorem destinations (p : Profile) : ∀ i : Site p,
    target p (callSite i).kind = (callSite i).entry := by
  cases p <;> decide +kernel

theorem geometry (p : Profile) : Geometry p (layout p) := by
  let b := layout p
  have ok : ∀ r ∈ b.regions p, r.base.toNat+r.size ≤ 2^64 := by
    simp only [Buffers.regions,Buffers.exclusive,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    cases p <;> decide +revert +kernel
  have pair : (b.exclusive p).Pairwise apart := by
    cases p <;> decide +revert +kernel
  have loans : ∀ r ∈ b.exclusive p, ∀ s ∈ [b.code p,b.args,b.reserveWord], apart r s := by
    simp only [Buffers.exclusive,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
    cases p <;> decide +revert +kernel
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ok,pair.imp (fun h => disjoint h),
    fun _ hr _ hs => disjoint (loans _ hr _ hs),?_,?_,?_,?_⟩
  · change 24 ≤ 240;decide
  · change 240 < 2^64;decide
  · change 8256 < 2^64;decide
  · change 1480 + 2520 ≤ 4000;decide
  · change 1480 ≤ 1480;decide
  · change 4000 + 1 * 352 ≤ 8256;decide
  · change 1480 % 8 = 0;decide
  · intro v mem
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> decide
  · cases p <;> decide +kernel
  · cases p <;> decide +kernel
  · intro r hr
    simp only [Buffers.regions,Buffers.exclusive,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Region.Contains <;> cases p <;> decide +kernel
  · intro k _
    change target p k ≠ continuation (parent p)
    cases p <;> cases k <;> decide +kernel
  · intro k _
    change ¬ (Region.mk (linkMap p).entry (fetchImage p).length).Contains (target p k)
    unfold Region.Contains
    cases p <;> cases k <;> decide +kernel
  · intro k j _ _
    change target p k = target p j → k = j
    cases p <;> cases k <;> cases j <;> decide +kernel

theorem linked (p : Profile) :
    (incoming p) ∈ (linkMap p).incoming ∧ Resolved (parent p) (calls p) ∧
    Located (parent p) (calls p) (layout p) ∧ Geometry p (layout p) :=
  ⟨List.getElem_mem _,fun _ => ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,destinations p⟩,geometry p⟩

end Quic.ConnTell.Registered.Example
