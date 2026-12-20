import Expected.QuicOnClientHelloAddressing
import Proofs.QuicOnClientHelloStack
import Proofs.QuicOnClientHelloExample
import Proofs.QuicTPReadWitness

namespace Quic.OnClientHello.Registered.Example

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead (Wire)
open Quic.TPRead.Registered (Valid context octets state)
open Quic.TPRead.Registered.Example (fixed apart disjoint)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def incoming (p : Profile) :=
  (linkMap p).incoming[0]'(by cases p <;> decide)

def parent (p : Profile) := fixed p (linkMap p).entry (incoming p).site
def calls (p : Profile) : Calls p := fun k => fixed p (callSite k).entry (callSite k).edge.site

def target (p : Profile) (k : Callee) : Address :=
  (((linkMap p).nested.find? (fun c => c.kind == k)).map Child.entry).getD 0

/-- Change only the presented connection ID. Both runs complete
    selection and reach the deferred reader. -/
def sample (good : Bool) : Wire :=
  OnClientHello.Example.message (if good then 1 else 2)

def layout (p : Profile) (good : Bool) : Buffers where
  entry := (linkMap p).entry
  stateBase := 0x1000000
  tls := 0x1003000
  connection := 0x1001000
  start := 0x1002000
  stop := 0x1002000 + BitVec.ofNat 64 (sample good).length
  work := 0x1009000
  sp := 0x1007000 + BitVec.ofNat 64 p.stack
  ret := continuation (parent p)
  child := target p

def memory (good : Bool) : Bytes := fun j =>
  if j = 0x1001010 ∨ j = 0x1001108 ∨ j = 0x1001110 then 1
  else if j < 0x1002000 then 0 else (sample good)[j - 0x1002000]?.getD 0

def view (m : Bytes) := fun j => m (0x1001000 + j)

theorem valid (good : Bool) : Valid (view (memory good)) := by
  constructor
  · cases good <;> decide +kernel
  · cases good <;> decide +kernel
  · intro; cases good <;> decide +kernel
  · intro _ _; cases good <;> decide +kernel

theorem inputs (good : Bool) :
    let m := view (memory good)
    (context m).server = true ∧
    octets (memory good) 0x1002000 (sample good).length = sample good ∧
    (reference (context m) false ⟨state m,none⟩ (sample good)).1 = (if good then 0 else 8) := by
  cases good <;> decide +kernel

theorem destinations (p : Profile) : ∀ i : Site p,
    target p (callSite i).kind = (callSite i).entry := by
  cases p <;> decide +kernel

theorem geometry (p : Profile) (good : Bool) :
    Geometry p (layout p good) := by
  let b := layout p good
  have ok : ∀ r ∈ b.regions p, r.base.toNat+r.size ≤ 2^64 := by
    simp only [Buffers.regions,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
    cases p <;> decide +revert +kernel
  have pair : (b.regions p).Pairwise apart := by
    cases p <;> decide +revert +kernel
  refine ⟨?_,?_,by change 0x1000000 ≤ (0x1002000 : Nat); decide,
    by change 0x1000000 ≤ (0x1001000 : Nat); decide,by change 0x1000000 ≤ (0x1003000 : Nat); decide,
    by change 0x1003000 % 8 = 0; decide,by change 0x1001000 % 8 = 0; decide,?_,by change 0x1009000 % 8 = 0; decide,
    by change 0x1009000 + 12120 ≤ 2^64; decide,?_,ok,
    pair.imp (fun h => disjoint h),?_,?_,?_,?_⟩
  · change (0x1002000#64).toNat ≤ (0x1002000#64 + BitVec.ofNat 64 (sample good).length).toNat
    cases good <;> decide
  · cases p <;> decide +revert +kernel
  · cases p <;> decide +revert +kernel
  · cases p <;> decide +revert +kernel
  · unfold Region.Contains
    cases p <;> decide +revert +kernel
  · intro k _
    change target p k ≠ continuation (parent p)
    cases p <;> cases k <;> decide +revert +kernel
  · intro k _
    change ¬ (Region.mk (linkMap p).entry (fetchImage p).length).Contains (target p k)
    unfold Region.Contains
    cases p <;> cases k <;> decide +kernel
  · intro k j _ _
    change target p k = target p j → k = j
    cases p <;> cases k <;> cases j <;> decide +kernel

theorem witness (p : Profile) (good : Bool) :
    (incoming p) ∈ (linkMap p).incoming ∧ Resolved (parent p) (calls p) ∧
    Located (parent p) (calls p) (layout p good) ∧
    Geometry p (layout p good) ∧ (layout p good).lengthRoom ∧ Valid (view (memory good)) ∧
    (context (view (memory good))).server = true ∧
    octets (memory good) (layout p good).start.toNat
      (layout p good).input.size = sample good ∧
    (reference (context (view (memory good))) false ⟨state (view (memory good)),none⟩
      (sample good)).1 = (if good then 0 else 8) := by
  have size : (layout p good).input.size = (sample good).length := by
    change (0x1002000#64 + BitVec.ofNat 64 (sample good).length).toNat -
      (0x1002000#64).toNat = _
    cases good <;> decide
  have room : (layout p good).lengthRoom := by
    change (0x1002000#64 + BitVec.ofNat 64 (sample good).length).toNat + 65535 < 2^64
    cases good <;> decide +kernel
  rw [size]
  exact ⟨List.getElem_mem _,fun _ => ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,destinations p⟩,
    geometry p good,room,valid good,inputs good⟩

end Quic.OnClientHello.Registered.Example
