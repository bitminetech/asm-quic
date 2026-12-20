import Expected.QuicStreamFrameData
import Proofs.QuicStreamFrameReader
import Proofs.QuicTPReadWitness

namespace Quic.StreamFrame.Registered.Example

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered.Example (fixed apart disjoint)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def incoming (p : Profile) :=
  (linkMap p).incoming[0]'(by cases p <;> decide)

def parent (p : Profile) := fixed p (linkMap p).entry (incoming p).site
def calls (p : Profile) : Calls p := fun k => fixed p (callSite k).entry (callSite k).edge.site

def target (p : Profile) (k : Callee) : Address :=
  (((linkMap p).nested.find? (fun c => c.kind == k)).map Child.entry).getD 0

inductive Mode where
  | sent | blocked | short | invalid
  deriving DecidableEq

def request (m : Mode) : Request :=
  ⟨if m = .short then 64 else 0,0,true,1,7,3,2,6,8192,
    ⟨6144,0,1⟩,⟨0,1,0,1200,0,if m = .blocked then 6 else 0,0,1⟩,
    by cases m <;> decide,by decide⟩

def layout (p : Profile) (m : Mode) : Buffers where
  entry := (linkMap p).entry
  arena := 0x1000000
  stream := 0x1001000
  request := 0x1002000
  packet := 0x1003000
  output := 0x1004000
  report := 0x1005000
  connOffset := 128
  q := request m
  sp := 0x1007000 + BitVec.ofNat 64 p.stack
  ret := continuation (parent p)
  child := target p

/-- The record at arena offset 4096 aliases the read-only state. The
    single payload byte follows the chunk header at offset 6144. -/
def memory (m : Mode) (v : UInt8) : Bytes := fun i =>
  if i = 0x1000000 + 1 then (32) else
  if i = 0x1000000 + 2328 then (1) else
  if i = 0x1000000 + 2360 then (176) else
  if i = 0x1000000 + 2361 then (4) else
  if i = 0x1000000 + 4096 then (7) else
  if i = 0x1000000 + 4128 then (if m = .short then 64 else 0) else
  if i = 0x1000000 + 4169 then (24) else
  if i = 0x1000000 + 4192 then (1) else
  if i = 0x1000000 + 6152 then (if m = .invalid then 0 else 1) else
  if i = 0x1000000 + 6160 then (v) else
  if i = 0x1000000 + 8200 then (1) else
  if i = 0x1000000 + 8208 then (1) else
  if i = 0x1000000 + 8216 then (3) else
  if i = 0x1000000 + 8224 then (128) else
  if i = 0x1000000 + 8240 then (6) else
  if i = 0x1000000 + 8248 then (2) else
  if i = 0x1000000 + 12336 then (if m = .blocked then 6 else 0) else
  0

def word (m : Mode) (v : UInt8) : Word :=
  fun a => BitVec.ofNat 64 (readLE (memory m v) a.toNat 8)

def byte (m : Mode) (v : UInt8) : Byte := fun a => (memory m v a.toNat).toBitVec

def expected (m : Mode) (v : UInt8) : Nat × (Nat × Nat) × List UInt8 :=
  match m with
  | .sent => (0,(1,6),[15,0,0,64,1,v])
  | .blocked => (0,(0,0),[])
  | .short => (1,(0,0),[])
  | .invalid => (2,(0,0),[])

def observeResult (r : Result) :=
  (r.status,r.report,match r with | .sent _ bytes => bytes | _ => [])

def fill (v : Bool) : UInt8 := if v then 0x5a else 0xc3

theorem inputs (p : Profile) (m : Mode) (v : Bool) :
    Inputs (layout p m) (word m (fill v)) := by
  constructor <;> dsimp only [layout,Buffers.connection] <;> cases m <;> cases v <;> first | decide +kernel | cases p <;> decide +kernel

theorem results (p : Profile) (m : Mode) (v : Bool) :
    observeResult (outcome (layout p m) (word m (fill v)) (byte m (fill v))) = expected m (fill v) := by
  change observeResult (outcome (layout .linuxRV m) _ _) = _
  cases m <;> cases v <;> decide +kernel

theorem destinations (p : Profile) : ∀ i : Site p,
    target p (callSite i).kind = (callSite i).entry := by
  cases p <;> decide +kernel

theorem geometry (p : Profile) (m : Mode) : Geometry p (layout p m) := by
  let b := layout p m
  have ok : ∀ r ∈ b.regions p, r.base.toNat+r.size ≤ 2^64 := by
    simp only [Buffers.regions,Buffers.exclusive,Buffers.inputs,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    cases p <;> cases m <;> decide +revert +kernel
  have pair : (b.exclusive p).Pairwise apart := by
    cases p <;> cases m <;> decide +revert +kernel
  have loans : ∀ r ∈ b.exclusive p, ∀ s ∈ b.code p :: b.inputs, apart r s := by
    simp only [Buffers.exclusive,Buffers.inputs,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
    cases p <;> cases m <;> decide +revert +kernel
  refine ⟨by change 2 < 8; decide,by change 128 + 2240 ≤ 8192; decide,
    by change 128 % 8 = 0; decide,?_,?_,?_,ok,pair.imp (fun h => disjoint h),
    fun _ hr _ hs => disjoint (loans _ hr _ hs),?_,?_,?_,?_⟩
  · intro v mem
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · cases p <;> cases m <;> decide +kernel
  · cases p <;> cases m <;> decide +kernel
  · unfold Region.Contains
    cases p <;> cases m <;> decide +kernel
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

theorem witness (p : Profile) (m : Mode) (v : Bool) :
    (incoming p) ∈ (linkMap p).incoming ∧ Resolved (parent p) (calls p) ∧
    Located (parent p) (calls p) (layout p m) ∧ Geometry p (layout p m) ∧
    Inputs (layout p m) (word m (fill v)) ∧
    observeResult (outcome (layout p m) (word m (fill v)) (byte m (fill v))) = expected m (fill v) :=
  ⟨List.getElem_mem _,fun _ => ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,destinations p⟩,
    geometry p m,inputs p m v,results p m v⟩

end Quic.StreamFrame.Registered.Example
