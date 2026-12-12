import Reference.QuicRangesAdd
import Expected.QuicCrxTouchesBaseline

namespace Quic.RangesAdd.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved Event)
open Quic.CrxTouches.Registered (Chain Obs Fits duration)

abbrev Word := BitVec 64

structure Layout where
  list : Address
  request : Address
  stack : Address
  code : Address
  continuation : Address
  deriving DecidableEq

def listBytes (memory : ByteMemory) (layout : Layout) : Nat :=
  let capacity := (requestAt memory layout.request.toNat).capacity
  if capacity = 4 ∨ capacity = 6 then RangesRemove.listSize capacity else 8

def listLoan (memory : ByteMemory) (layout : Layout) : Region :=
  ⟨layout.list, listBytes memory layout⟩

def requestLoan (layout : Layout) : Region := ⟨layout.request, 24⟩

def codeLoan (layout : Layout) (image : List UInt8) : Region :=
  ⟨layout.code, image.length⟩

def stackLoan (layout : Layout) (profile : Profile) : Region :=
  ⟨layout.stack, profile.stack⟩

structure Loans (profile : Profile) (image : List UInt8) (memory : ByteMemory)
    (layout : Layout) : Prop where
  list : (listLoan memory layout).Valid
  request : (requestLoan layout).Valid
  code : (codeLoan layout image).Valid
  stack : (stackLoan layout profile).Valid
  listAlignment : layout.list.toNat % 8 = 0
  requestAlignment : layout.request.toNat % 8 = 0
  stackAlignment : layout.stack.toNat % 16 = profile.stack
  listRequest : (listLoan memory layout).Disjoint (requestLoan layout)
  listCode : (listLoan memory layout).Disjoint (codeLoan layout image)
  listStack : (listLoan memory layout).Disjoint (stackLoan layout profile)
  continuationCode : ¬ (codeLoan layout image).Contains layout.continuation
  activeOrder : let count := RangesRemove.count memory layout.list.toNat
    let capacity := (requestAt memory layout.request.toNat).capacity
    RangesRemove.supportedCapacity capacity → count ≤ capacity →
      wellFormed (active memory layout.list.toNat)

def safe (profile : Profile) (image : List UInt8) (memory : ByteMemory)
    (layout : Layout) (event : Event) : Prop :=
  0 < event.width ∧ match event.kind with
  | .fetch => Fits (codeLoan layout image) event
  | .read => Fits (listLoan memory layout) event ∨ Fits (requestLoan layout) event ∨
    (profile.stack = 8 ∧ Fits (stackLoan layout profile) event)
  | .write => Fits (listLoan memory layout) event

/-- Header metadata and inactive room do not supply public branch inputs. -/
def PublicInputs (before other : ByteMemory) (layout : Layout) : Prop :=
  let base := layout.list.toNat
  let request := requestAt before layout.request.toNat
  requestAt other layout.request.toNat = request ∧
  RangesRemove.count before base = RangesRemove.count other base ∧
  (RangesRemove.supportedCapacity request.capacity →
    RangesRemove.count before base ≤ request.capacity →
    active before base = active other base)

structure Model (profile : Profile) where
  Entry : Type
  State : Type
  image : List UInt8
  layout : Load profile → Entry → Layout
  initial : Entry → State
  admitted : Load profile → Entry → Prop
  step : Load profile → Entry → State → Obs → State → Prop
  before : Entry → ByteMemory
  after : Entry → State → ByteMemory
  complete : Load profile → Entry → State → Prop
  abi : Load profile → Entry → State → Prop
  status : State → Word
  bound : Nat

def Entered {profile : Profile} (m : Model profile) (load : Load profile) (c : m.Entry) : Prop :=
  m.admitted load c ∧ Loans profile m.image (m.before c) (m.layout load c)

def Runs {profile : Profile} (m : Model profile) (load : Load profile) (c : m.Entry)
    (trace : List Obs) (t : m.State) : Prop := Chain (m.step load c) (m.initial c) trace t

def AllRuns {profile : Profile} (m : Model profile)
    (P : Load profile → m.Entry → List Obs → m.State → Prop) : Prop :=
  ∀ load c trace t, Entered m load c → Runs m load c trace t → P load c trace t

def Completed {profile : Profile} (m : Model profile)
    (P : Load profile → m.Entry → List Obs → m.State → Prop) : Prop :=
  AllRuns m fun load c trace t => m.complete load c t → P load c trace t

def result {profile : Profile} (m : Model profile) (load : Load profile) (c : m.Entry) :
    UInt64 × ByteMemory :=
  let layout := m.layout load c
  reference (m.before c) layout.list.toNat layout.request.toNat

def MatchOutput {profile : Profile} (m : Model profile) : Prop :=
  Completed m fun load c _ t => m.after c t = (result m load c).2

def ValidOutput {profile : Profile} (m : Model profile) : Prop :=
  Completed m fun load c _ t => m.status t = 0 →
    let layout := m.layout load c
    let cap := (requestAt (m.before c) layout.request.toNat).capacity
    RangesRemove.count (m.after c t) layout.list.toNat ≤ cap ∧
      wellFormed (active (m.after c t) layout.list.toNat)

def MemorySafe {profile : Profile} (m : Model profile) : Prop :=
  (AllRuns m fun load c trace _ =>
    ∀ o ∈ trace, safe profile m.image (m.before c) (m.layout load c) o.fetch ∧
      ∀ e ∈ o.data, safe profile m.image (m.before c) (m.layout load c) e) ∧
  (Completed m fun load c _ t => ∀ a,
    a < (m.layout load c).list.toNat ∨
      (m.layout load c).list.toNat + listBytes (m.before c) (m.layout load c) ≤ a →
    m.after c t a = m.before c a)

def Terminates {profile : Profile} (m : Model profile) : Prop :=
  (∀ load c, Entered m load c → ∃ trace t, Runs m load c trace t ∧ m.complete load c t) ∧
  (AllRuns m fun _ _ trace _ => trace.length ≤ m.bound)

def Paired {profile : Profile} (m : Model profile)
    (P : Load profile → m.Entry → List Obs → m.State → m.Entry → List Obs → m.State → Prop) : Prop :=
  ∀ load other c d tc td sc sd, Entered m load c → Entered m other d →
    m.layout load c = m.layout other d →
    PublicInputs (m.before c) (m.before d) (m.layout load c) →
    Runs m load c tc sc → Runs m other d td sd →
    m.complete load c sc → m.complete other d sd → P load c tc sc d td sd

def PublicOutput {profile : Profile} (m : Model profile) : Prop :=
  Paired m fun load c _ sc d _ sd =>
    let layout := m.layout load c
    let count := RangesRemove.count (m.after c sc) layout.list.toNat
    m.status sc = m.status sd ∧ RangesRemove.count (m.after d sd) layout.list.toNat = count ∧
    (RangesRemove.supportedCapacity (requestAt (m.before c) layout.request.toNat).capacity →
      count ≤ (requestAt (m.before c) layout.request.toNat).capacity →
      active (m.after c sc) layout.list.toNat = active (m.after d sd) layout.list.toNat)

def Rollback {profile : Profile} (m : Model profile) : Prop :=
  Completed m fun _ c _ t => m.status t ≠ 0 → m.after c t = m.before c

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Completed m fun load c _ t => m.status t = (result m load c).1.toBitVec
    capacity := Completed m fun load c _ t => m.status t = 1 → (result m load c).1 = 1
    output := MatchOutput m ∧ ValidOutput m
    independence := PublicOutput m
    rollback := Rollback m
    commits := MatchOutput m ∧ Rollback m
    footprint := MemorySafe m
    abi := Completed m fun load c _ t => m.abi load c t
    execution := Terminates m
    trace := Paired m fun _ _ a _ _ b _ => a = b
    disclosure := MatchOutput m ∧ PublicOutput m
    timing := Paired m fun _ _ a _ _ b _ => ∀ c f, duration c f a = duration c f b
    interaction := AllRuns m fun _ _ trace _ => trace.flatMap Obs.effects = [] }

end Quic.RangesAdd.Registered
