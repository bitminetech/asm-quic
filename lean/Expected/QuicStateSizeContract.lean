import Reference.QuicStateSize
import Expected.QuicStateSizeImages
import Expected.QuicLayoutContract

namespace Quic.StateSize.Registered
open Quic.Baseline Quic.Put24.Contract
open Quic.Layout (Bytes configPrefix resultSize status readWord)
open Quic.Layout.Registered (Observation Machine configOffsets timed)

structure Buffers where
  entry : Address
  layout : Address
  config : Address
  result : Address
  sp : Address
  ret : Address
  deriving DecidableEq

def stackSize : Profile → Nat
  | .linuxRV => 160
  | _ => 144

def stackBase (p : Profile) (q : Buffers) := q.sp - BitVec.ofNat 64 (stackSize p)

def extentOffset : Profile → Nat
  | .linuxRV => 112
  | .linuxArm | .windowsArm | .macosArm => 0
  | _ => 40

def Buffers.stack (q : Buffers) (p : Profile) : Region :=
  ⟨stackBase p q,stackSize p + p.stack⟩
def Buffers.scratch (q : Buffers) (p : Profile) : Region := ⟨stackBase p q,stackSize p⟩
def Buffers.output (q : Buffers) : Region := ⟨q.result,8⟩
def Buffers.input (q : Buffers) : Region := ⟨q.config,configPrefix⟩
def Buffers.code (q : Buffers) (p : Profile) : Region := ⟨q.entry,(image p).length⟩
def Buffers.child (q : Buffers) (p : Profile) : Region :=
  ⟨q.layout,(Quic.Layout.Registered.fetchImage p).length⟩

structure Geometry (p : Profile) (q : Buffers) : Prop where
  align : q.config.toNat % 8 = 0 ∧ q.result.toNat % 8 = 0 ∧ q.sp.toNat % 16 = p.stack
  stackRoom : stackSize p ≤ q.sp.toNat
  stackValid : (q.stack p).Valid
  inputValid : q.input.Valid
  outputValid : q.output.Valid
  codeValid : (q.code p).Valid
  layoutValid : (q.child p).Valid
  stackApart : ∀ r ∈ [q.input,q.output,q.code p,q.child p], (q.stack p).Disjoint r
  resultApart : ∀ r ∈ [q.input,q.code p,q.child p], q.output.Disjoint r
  distinct : (q.code p).Disjoint (q.child p)
  outside : ∀ r ∈ [q.code p,q.child p,q.stack p,q.output], ¬ r.Contains q.ret

def childKey (p : Profile) (q : Buffers) (cfg : Bytes) : Quic.Layout.Registered.Public :=
  let ix := stackBase p q + BitVec.ofNat 64 (extentOffset p)
  ⟨q.layout,q.config,ix,ix+16,stackBase p q,
   q.entry + BitVec.ofNat 64 (childSite p + p.callLength),configPrefix,resultSize,
   configOffsets.map (readWord cfg)⟩

inductive Operand where
  | none
  | stack (write : Bool) (offset width : Nat)
  | output

structure Site where
  offset : Nat
  width : Nat
  data : Operand

def Site.event (p : Profile) (q : Buffers) (s : Site) : Observation :=
  let pc := q.entry + BitVec.ofNat 64 s.offset
  let fetch : List Event := [⟨.fetch,pc,s.width⟩]
  match s.data with
  | .none => ⟨pc,fetch,[],[]⟩
  | .stack write d n =>
    let v := stackBase p q + BitVec.ofNat 64 d
    if write then ⟨pc,fetch,[],[⟨.write,v,n⟩]⟩ else ⟨pc,fetch,[⟨.read,v,n⟩],[]⟩
  | .output => ⟨pc,fetch,[],[⟨.write,q.result,8⟩]⟩

def Site.safe (p : Profile) (success : Bool) (s : Site) : Bool :=
  0 < s.width && s.offset+s.width ≤ (image p).length &&
  match s.data with
  | .none => true
  | .stack write d n => 0 < n && d+n ≤ stackSize p + (if write then 0 else p.stack)
  | .output => success

structure Model (p : Profile) where
  child : Machine p
  Initial : Type
  Final : Type
  entry : Load p → Initial → Prop
  callee : Initial → Load p
  buffers : Load p → Initial → Buffers
  config : Initial → Bytes
  before : Initial → Address → Option UInt8
  after : Final → Address → Option UInt8
  code : List Site
  finish : Bool → List Site
  enter : Load p → Initial → List Observation → child.State → Prop
  leave : Load p → Initial → child.State → List Observation → Final → Prop
  result : Final → Option Address
  abi : Load p → Initial → Final → Prop

variable {p : Profile}

structure Path (m : Model p) (l : Load p) (a : m.Initial) (t : m.Final) where
  start : m.child.State
  done : m.child.State
  pre : List Observation
  inner : List Observation
  post : List Observation
  enter : m.enter l a pre start
  layout : m.child.fetched (m.callee a) start inner done
  leave : m.leave l a done post t

def Path.events {m : Model p} {l a t} (x : Path m l a t) := x.pre ++ x.inner ++ x.post

def Model.All (m : Model p) (P : ∀ l a t, Path m l a t → Prop) :=
  ∀ l a t x, m.entry l a → P l a t x

def success (b : Bytes) := (output b).isSome

def Model.frame (m : Model p) (l : Load p) (a : m.Initial) (t : m.Final) : Prop :=
  let q := m.buffers l a
  ∀ v, ¬ (q.scratch p).Contains v → (success (m.config a) = true → ¬ q.output.Contains v) →
    m.after t v = m.before a v

def Model.value (m : Model p) (l : Load p) (a : m.Initial) (t : m.Final) : Prop :=
  ∀ n, output (m.config a) = some n → n < 2^64 ∧
    ∀ i < 8, m.after t ((m.buffers l a).result + BitVec.ofNat 64 i) = some (encoded n i)

def Model.called (m : Model p) :=
  ∀ l a tr s, m.entry l a → m.enter l a tr s →
    m.child.admitted (m.callee a) s ∧
    m.child.publicKey (m.callee a) s = childKey p (m.buffers l a) (m.config a) ∧
    m.child.reference (m.callee a) s = reference (m.config a)

def Model.scope (m : Model p) := m.All fun l a _ x =>
  let q := m.buffers l a
  let ok := success (m.config a)
  Geometry p q ∧ x.pre = m.code.map (Site.event p q) ∧
  x.post = (m.finish ok).map (Site.event p q) ∧
  (m.code ++ m.finish ok).all (Site.safe p ok) = true ∧
  Quic.Layout.Registered.Footprint p m.child.image (childKey p q (m.config a)) x.inner

def Model.progress (m : Model p) :=
  (∀ l a, m.entry l a → ∃ t, Nonempty (Path m l a t)) ∧
    m.All fun _ _ _ x => x.events.length ≤ 160

def Model.publicTrace (m : Model p) {α : Type} (project : List Observation → α) :=
  ∀ l a t a' t' (x : Path m l a t) (y : Path m l a' t'), m.entry l a → m.entry l a' →
    m.callee a = m.callee a' → m.buffers l a = m.buffers l a' →
    configOffsets.map (readWord (m.config a)) = configOffsets.map (readWord (m.config a')) →
    project x.events = project y.events

def Model.claim (m : Model p) : Requirements :=
  let st := m.All fun _ a t _ => m.result t = some (BitVec.ofNat 64 (status (reference (m.config a))))
  let out := m.All fun l a t _ => m.value l a t ∧ m.frame l a t
  let ctrl := m.publicTrace id
  let footprint := m.scope ∧ m.All fun l a t _ => m.frame l a t
  let effects := m.called ∧ m.scope ∧ m.All fun l a t _ => m.abi l a t
  { requirements {
      image := image p
      loading := LoadPreserved p
      status := st
      capacity := m.All fun _ _ t _ => m.result t ≠ some 1
      output := out
      independence := out ∧ ctrl
      rollback := m.All fun l a t _ => m.result t ≠ some 0 →
        ∀ v, ¬ ((m.buffers l a).scratch p).Contains v → m.after t v = m.before a v
      commits := out
      footprint := footprint
      abi := m.All fun l a t _ => m.abi l a t
      execution := m.progress
      trace := ctrl
      disclosure := st ∧ out ∧ m.scope
      timing := ∀ timing env, m.publicTrace (timed timing env)
      interaction := effects
    } with calleePreconditions := m.called }

end Quic.StateSize.Registered
