import Expected.QuicPacketBuildData
import Proofs.QuicPacketBuildStack
import Proofs.QuicTPReadWitness

namespace Quic.PacketBuild.Registered.Example

open Quic.AppFrames.Registered (Slot LossImage Assigned WellFormed)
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

inductive Mode where
  | sent | blocked | retry | empty
  deriving DecidableEq

def source : StreamOut.Source :=
  ⟨0,7,0,0,0,0,1,0,1,8192,⟨6144,0,1⟩,2,6,
    by decide,by decide,by decide,by decide,by decide⟩

def losses : StreamOut.Losses := ⟨0,fun _ => ⟨0,0⟩⟩

def space : Mode → Nat
  | .sent => 2
  | .empty => 1
  | _ => 0

def tokenLength : Mode → Nat
  | .blocked => 64
  | .retry => 1
  | _ => 0

def layout (p : Profile) (m : Mode) : Buffers where
  entry := (linkMap p).entry
  arena := 0x1000000
  request := 0x1002000
  packet := 0x1003000
  output := 0x1004000
  destinationSize := 2
  client := true
  keyPhase := 1
  tokenOffset := 6400
  tokenSize := tokenLength m
  number := 255
  connOffset := 1480
  table := 4000
  slots := [.unassigned 1,.assigned source 16 losses]
  q := ⟨2,30,0,4294967296,0,0,1,8192,by decide,by decide,by decide,by decide⟩
  start := 1104
  space := space m
  phase := 2
  now := 0
  received := 0
  ranges := []
  handshakeKeys := 0
  appKeys := 0
  error := 0
  cryptoOffset := 6200
  cryptoSize := if m = .empty then 0 else 1
  cryptoSent := 0
  ackCount := 0
  ackAt := 0
  errorBound := by decide
  cryptoBound := by split <;> decide
  flags := 16832
  pending := true
  sent := 0
  gate := ⟨0,1,0,1200,0,0,0,1⟩
  sp := 0x1007000 + BitVec.ofNat 64 p.stack
  ret := continuation (parent p)
  child := target p

/-- One connection at 1480, two slots at 4000 and 4352 and one chunk at 6144. -/
def memory (m : Mode) (v : UInt8) : Bytes := fun i =>
  if i = 0x1000000 + 1 then (32) else
  if i = 0x1000000 + 928 then (160) else
  if i = 0x1000000 + 929 then (15) else
  if i = 0x1000000 + 3592 then (1) else
  if i = 0x1000000 + 3680 then (1) else
  if i = 0x1000000 + 3712 then (176) else
  if i = 0x1000000 + 3713 then (4) else
  if i = 0x1000000 + 1552 then 192 else
  if i = 0x1000000 + 1553 then 65 else
  if i = 0x1000000 + 1708 then 1 else
  if i = 0x1000000 + 3664 then 1 else
  if i = 0x1000000 + 3856 then v else
  if i = 0x1000000 + 4000 then 7 else
  if i ≥ 0x1000000 + 4024 ∧ i < 0x1000000 + 4032 then 255 else
  if i = 0x1000000 + 4048 then 16 else
  if i = 0x1000000 + 4073 then 24 else
  if i = 0x1000000 + 4096 then 1 else
  if i = 0x1000000 + 4120 then 1 else
  if i ≥ 0x1000000 + 4384 ∧ i < 0x1000000 + 4392 then 255 else
  if i = 0x1000000 + 6152 then 1 else
  if i = 0x1000000 + 6160 then v else
  if i = 0x1000000 + 8192 then 200 else
  if i = 0x1000000 + 8193 then 5 else
  if i = 0x1000000 + 1488 then 2 else
  if i = 0x1000000 + 1832 + 496 * space m then 255 else
  if i = 0x1000000 + 2192 + 496 * space m then 56 else
  if i = 0x1000000 + 2193 + 496 * space m then 24 else
  if i = 0x1000000 + 2200 + 496 * space m then (if m = .empty then 0 else 1) else
  if i = 0x1000000 + 6200 then v else
  if i = 0x1000000 + 8200 then UInt8.ofNat (space m) else
  if i = 0x1000000 + 8208 then 80 else
  if i = 0x1000000 + 8209 then 4 else
  if i = 0x1000000 + 1584 then 2 else
  if i = 0x1000000 + 1592 then v else
  if i = 0x1000000 + 1593 then 0x19 else
  if i = 0x1000000 + 3472 then 1 else
  if i = 0x1000000 + 1809 then 25 else
  if i = 0x1000000 + 1816 then UInt8.ofNat (tokenLength m) else
  if i = 0x1000000 + 6400 then v else
  0

def word (m : Mode) (v : UInt8) : Word :=
  fun a => BitVec.ofNat 64 (readLE (memory m v) a.toNat 8)

def byte (m : Mode) (v : UInt8) : Byte := fun a => (memory m v a.toNat).toBitVec

def expected (m : Mode) (v : UInt8) : Nat × Nat × Nat × List UInt8 :=
  match m with
  | .sent => (7,256,6,[6,0,64,1,v,30,27,v,0,0,0,0,0,0,0,25,192,0,0,1,0,0,0,0,
      16,0,18,0,15,0,0,64,1,v])
  | .blocked => (0,255,0,[])
  | .retry => (25,256,1,[6,0,64,1,v])
  | .empty => (23,255,0,[])

def observeResult (r : Result) :=
  (r.head.size,r.nextNumber.toNat,r.frames.app.gate.referenceCount.toNat,r.frames.app.wire)

def fill (v : Bool) : UInt8 := if v then 0x5a else 0xc3

theorem inputs (p : Profile) (m : Mode) (v : Bool) :
    Inputs (layout p m) (word m (fill v)) := by
  have loss : LossImage (0x1000000 + 4000) (word m (fill v)) losses := by
    constructor
    · cases m <;> cases v <;> decide +kernel
    all_goals
      intro i bound
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> cases m <;> cases v <;> decide +kernel
  have data : Assigned (0x1000000 + 4000) (word m (fill v)) source 16 losses := by
    constructor <;> first | exact loss | (cases m <;> cases v <;> decide +kernel)
  constructor
  case ranges =>
    intro i r h
    simp [layout] at h
  case chain =>
    refine ⟨?_,?_,?_,data,True.intro⟩ <;>
      dsimp only [layout,Buffers.stream,Buffers.streamOffset,Slot.index] <;>
      cases m <;> cases v <;> decide +kernel
  all_goals
    simp only [layout,Buffers.connection,Buffers.sprec,Buffers.spaceOffset,if_true]
    cases m <;> cases v <;> decide +kernel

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
  let l0 : StreamAt.Layout 4000 0 :=
    ⟨0x1000000,8192,1,2,6144,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide⟩
  let l1 : StreamAt.Layout 4000 1 :=
    ⟨0x1000000,8192,1,2,6144,by decide,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,ok,pair.imp (fun h => disjoint h),
    fun _ hr _ hs => disjoint (loans _ hr _ hs),?_,?_,?_,?_⟩
  · change 1104 ≤ 1104;decide
  · change 2 ≤ 20;decide
  · change (1 : UInt64).toNat ≤ 1;decide
  · change (255 : UInt64).toNat < 2^62;decide
  · intro _
    dsimp only [layout]
    cases m <;> decide
  · rfl
  · rfl
  · change (0x1004000 : Address).toNat + 1200 ≤ 2^64;decide
  · dsimp only [layout];cases m <;> decide
  · exact Nat.zero_le _
  · intro _
    dsimp only [layout];cases m <;> decide
  · change 0 < 2^64;decide
  · change 0 < 2^64;decide
  · intro r rs h;cases h
  · change 1480 + 2520 ≤ 4000; decide
  · change 1480 ≤ 1480; decide
  · exact ⟨1,by decide,by decide,rfl,by change 4000 ≤ 8192; decide,0,by decide,rfl⟩
  · change ([1,0] : List UInt32).Nodup; decide
  · intro x hx
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨l1,rfl,rfl⟩
    · exact ⟨l0,rfl,rfl⟩
  · intro q f ls hx
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false,Slot.assigned.injEq,
      reduceCtorEq,false_or] at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    simp [WellFormed,source,losses]
  · change 1480 % 8 = 0; decide
  · intro v mem
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> decide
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
    {k : StreamRead.Public} (queue : k.queue = source.queue)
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
    (lo : 6144 ≤ i) (hi : i ≤ 6200) : stable (layout p m) i := by
  have before : ∀ r ∈ (layout p m).changes, r.base.toNat + r.size ≤ 0x1000000 + 6144 := by
    simp only [Buffers.changes,Buffers.changed,Buffers.sprec,Buffers.fields,Buffers.stream,Buffers.streamOffset,Buffers.connection,layout,source,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    cases m <;> decide +kernel
  intro r mem live
  have lt := live.2
  change (0x1000000 + BitVec.ofNat 64 i : Address).toNat < r.base.toNat + r.size at lt
  have := before r mem
  simp [BitVec.toNat_add] at lt
  omega

theorem borrowed (p : Profile) (m : Mode) (v : Bool) :
    Loans (layout p m) (word m (fill v)) headerLoan dataLoan := by
  constructor
  · intro q f ls hx k queue arena _
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false,Slot.assigned.injEq,
      reduceCtorEq,false_or] at hx
    obtain ⟨eq,_,_⟩ := hx
    subst q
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
  · intro i hi
    have : i < 1 := by simp only [layout] at hi;split at hi <;> omega
    apply loanStable
    all_goals change _ ≤ _;simp only [layout];omega
  · intro link loan i hi j hj
    unfold headerLoan at loan
    have : j < 1 := by simp only [layout] at hj;split at hj <;> omega
    change link+i ≠ 6200+j
    omega

theorem witness (p : Profile) (m : Mode) (v : Bool) :
    (incoming p) ∈ (linkMap p).incoming ∧ Resolved (parent p) (calls p) ∧
    Located (parent p) (calls p) (layout p m) ∧ Geometry p (layout p m) ∧
    Inputs (layout p m) (word m (fill v)) ∧
    Loans (layout p m) (word m (fill v)) headerLoan dataLoan ∧
    observeResult (outcome (layout p m) (word m (fill v)) (byte m (fill v))) = expected m (fill v) :=
  ⟨List.getElem_mem _,fun _ => ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,destinations p⟩,
    geometry p m,inputs p m v,borrowed p m v,results p m v⟩

end Quic.PacketBuild.Registered.Example
