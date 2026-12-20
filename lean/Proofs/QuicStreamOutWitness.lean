import Expected.QuicStreamOutData
import Proofs.QuicStreamOutStack
import Proofs.QuicTPReadWitness

namespace Quic.StreamOut.Registered.Example

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered.Example (fixed apart disjoint)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def incoming (p : Profile) :=
  (linkMap p).incoming[0]'(by cases p <;> decide)

def parent (p : Profile) := fixed p (linkMap p).entry (incoming p).site
def calls (p : Profile) : Calls p := fun k => fixed p (callSite k).entry (callSite k).edge.site

def target (p : Profile) (k : Callee) : Address :=
  (((linkMap p).nested.find? (fun c => c.kind == k)).map Child.entry).getD 0

inductive Mode where
  | sent | blocked | replay | reset | invalid
  deriving DecidableEq

def room (m : Mode) := if m = .reset then 25 else if m = .replay then 11 else 6

def source (m : Mode) : Source :=
  ⟨0,7,0,0,0,if m = .replay then 1 else 0,1,0,1,8192,
    ⟨6144,0,1⟩,2,room m,by decide,by decide,by decide,
    by cases m <;> decide,by cases m <;> decide⟩

def layout (p : Profile) (m : Mode) : Buffers where
  entry := (linkMap p).entry
  arena := 0x1000000
  request := 0x1002000
  packet := 0x1003000
  output := 0x1004000
  report := 0x1005000
  connOffset := 1480
  table := 4000
  streamOffset := 4000
  q := source m
  flags := if m = .replay then 160 else if m = .reset then 2560 else 16
  losses := ⟨if m = .replay then 1 else 0,fun i => ⟨0,if m = .replay ∧ i = 0 then 1 else 0⟩⟩
  gate := ⟨0,1,0,1200,0,if m = .blocked then 6 else 0,0,1⟩
  sp := 0x1007000 + BitVec.ofNat 64 p.stack
  ret := continuation (parent p)
  child := target p

/-- One connection at 1480, one stream at 4000 and one chunk at 6144. -/
def memory (m : Mode) (v : UInt8) : Bytes := fun i =>
  if i = 0x1000000 + 1 then (32) else
  if i = 0x1000000 + 928 then (160) else
  if i = 0x1000000 + 929 then (15) else
  if i = 0x1000000 + 3592 then (1) else
  if i = 0x1000000 + 3680 then (1) else
  if i = 0x1000000 + 3712 then (176) else
  if i = 0x1000000 + 3713 then (4) else
  if i = 0x1000000 + 4000 then (7) else
  if i = 0x1000000 + 4048 then (if m = .replay then 160 else if m = .reset then 0 else 16) else
  if i = 0x1000000 + 4049 then (if m = .reset then 10 else 0) else
  if i = 0x1000000 + 4073 then (24) else
  if i = 0x1000000 + 4096 then (1) else
  if i = 0x1000000 + 4104 then (if m = .replay then 1 else 0) else
  if i = 0x1000000 + 4120 then (1) else
  if i = 0x1000000 + 4128 then (if m = .replay then 1 else 0) else
  if i = 0x1000000 + 4144 then (if m = .replay then 1 else 0) else
  if i = 0x1000000 + 6152 then (if m = .invalid then 0 else 1) else
  if i = 0x1000000 + 6160 then (v) else
  if i = 0x1000000 + 8192 then (160) else
  if i = 0x1000000 + 8193 then (15) else
  if i = 0x1000000 + 8200 then (200) else
  if i = 0x1000000 + 8201 then (5) else
  if i = 0x1000000 + 8216 then (UInt8.ofNat (room m)) else
  if i = 0x1000000 + 8224 then (2) else
  if i = 0x1000000 + 12336 then (if m = .blocked then 6 else 0) else
  0

def word (m : Mode) (v : UInt8) : Word :=
  fun a => BitVec.ofNat 64 (readLE (memory m v) a.toNat 8)

def byte (m : Mode) (v : UInt8) : Byte := fun a => (memory m v a.toNat).toBitVec

def expected (m : Mode) (v : UInt8) : Nat × Nat × Nat × Nat × Nat × List UInt8 :=
  match m with
  | .sent => (48,1,1,0,1,[15,0,0,64,1,v])
  | .blocked => (16,0,0,0,6,[])
  | .replay => (32,1,0,0,2,[14,0,0,64,1,v,15,0,1,64,0])
  | .reset => (2048,0,0,0,1,[4,0,0,0])
  | .invalid => (16,0,0,0,0,[])

def observeResult (r : State) :=
  (r.flags.toNat,r.sent,r.connSent,r.losses.count,r.gate.referenceCount.toNat,r.wire)

def fill (v : Bool) : UInt8 := if v then 0x5a else 0xc3

theorem inputs (p : Profile) (m : Mode) (v : Bool) :
    Inputs (layout p m) (word m (fill v)) := by
  have loss : LossImage (layout p m) (word m (fill v)) (layout p m).losses := by
    constructor
    · change ((word m (fill v) (0x1000000 + 4128)).setWidth 8).toNat = (layout .linuxRV m).losses.count
      cases m <;> cases v <;> decide +kernel
    all_goals
      intro i bound
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      dsimp only [rangeAt,layout,Buffers.stream]
      rcases this with rfl|rfl|rfl|rfl <;> cases m <;> cases v <;> decide +kernel
  constructor <;> first | exact loss | (dsimp only [layout,Buffers.connection,Buffers.stream]; cases m <;> cases v <;> decide +kernel)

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
  let l : StreamIndex.Layout 4000 4000 :=
    ⟨0,⟨0x1000000,8192,1,1,6144,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide⟩,by decide⟩
  refine ⟨?_,?_,?_,?_,?_,⟨l,rfl,rfl,rfl,0,by change 0 < 1; decide,rfl⟩,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,ok,pair.imp (fun h => disjoint h),fun _ hr _ hs => disjoint (loans _ hr _ hs),?_,?_,?_,?_⟩
  · change 2 < 8; decide
  · change 1480 + 2520 ≤ 4000; decide
  · change 1480 ≤ 1480; decide
  · rfl
  · change 4000 + 352 ≤ 8192; decide
  · dsimp only [layout]; cases m <;> decide
  · change 1 < 2^62; decide
  · dsimp only [layout]; cases m <;> decide
  · dsimp only [layout]; cases m <;> decide
  · intro i hi
    have small : i < 1 := by
      simp only [layout] at hi
      split at hi <;> omega
    have eq : i = 0 := by omega
    subst i
    cases m <;> simp [layout,source] at hi ⊢
  · intro i j lt hj
    simp only [layout] at hj
    split at hj <;> omega
  · change 1480 % 8 = 0; decide
  · intro v mem
    simp only [layout,Buffers.stream,List.mem_cons,List.not_mem_nil,or_false] at mem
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

def headerLoan (i : Nat) := i = 6144
def dataLoan (i : Nat) := i = 6160

private theorem singleChunk (p : Profile) (m : Mode) (v : Bool)
    {k : StreamRead.Public} (queue : k.queue = (layout p m).q.queue)
    {link left : Nat} (reach : StreamRead.Reaches k
      (StreamRead.metadata (word m (fill v)) (layout p m).arena) link left)
    (valid : StreamRead.headerFits k.values.arenaExtent link) :
    link = 6144 ∧ left = 1 := by
  induction reach with
  | head => rw [queue]; exact ⟨rfl,rfl⟩
  | next prior head chunk ih =>
    obtain ⟨rfl,_⟩ := ih head
    have zero : (StreamRead.metadata (word m (fill v)) 0x1000000 6144).next = 0 := by
      cases m <;> cases v <;> decide +kernel
    have pos := valid.1
    change 0 < (StreamRead.metadata (word m (fill v)) 0x1000000 6144).next at pos
    rw [zero] at pos
    exact absurd pos (Nat.lt_irrefl _)

private theorem loanStable (p : Profile) (m : Mode) {i : Nat}
    (lo : 6144 ≤ i) (hi : i ≤ 6160) : stable (layout p m) i := by
  have before : ∀ r ∈ (layout p m).changed, r.base.toNat + r.size ≤ 0x1000000 + 6144 := by
    simp only [Buffers.changed,Buffers.stream,Buffers.connection,layout,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    decide +kernel
  intro r mem live
  have lt := live.2
  change (0x1000000 + BitVec.ofNat 64 i : Address).toNat < r.base.toNat + r.size at lt
  have := before r mem
  simp [BitVec.toNat_add] at lt
  omega

theorem borrowed (p : Profile) (m : Mode) (v : Bool) :
    Loans (layout p m) (word m (fill v)) headerLoan dataLoan := by
  constructor
  · intro k queue arena _
    constructor
    · intro _ _ _ link left reach valid
      rw [arena] at reach
      exact (singleChunk p m v queue reach valid).1
    · intro _ _ _ link left reach valid fit i bound
      rw [arena] at reach
      obtain ⟨eq,one⟩ := singleChunk p m v queue reach valid
      have len := fit.2.1
      unfold dataLoan
      clear fit valid reach arena queue
      omega
  · intro link loan i hi
    unfold headerLoan at loan
    exact loanStable p m (by omega) (by omega)
  · intro i loan
    unfold dataLoan at loan
    exact loanStable p m (by omega) (by omega)

theorem witness (p : Profile) (m : Mode) (v : Bool) :
    (incoming p) ∈ (linkMap p).incoming ∧ Resolved (parent p) (calls p) ∧
    Located (parent p) (calls p) (layout p m) ∧ Geometry p (layout p m) ∧
    Inputs (layout p m) (word m (fill v)) ∧
    Loans (layout p m) (word m (fill v)) headerLoan dataLoan ∧
    observeResult (outcome (layout p m) (word m (fill v)) (byte m (fill v))) = expected m (fill v) :=
  ⟨List.getElem_mem _,fun _ => ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,destinations p⟩,
    geometry p m,inputs p m v,borrowed p m v,results p m v⟩

end Quic.StreamOut.Registered.Example
