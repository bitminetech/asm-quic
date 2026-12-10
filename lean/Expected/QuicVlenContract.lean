import Expected.QuicPut24Contract
import Reference.QuicVlen

namespace Quic.Vlen.Registered

open Quic.Baseline Quic.Put24.Contract

structure Key extends Public where
  width : Nat
  deriving DecidableEq

def selectedWidth (v : Address) : Nat :=
  if v.toNat < 64 then 1 else if v.toNat < 16384 then 2
  else if v.toNat < 1073741824 then 4 else 8

def textSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 53
  | .linuxRV => 48
  | _ => 76

/-- Retired instruction offsets and encoded instruction lengths for each public width. -/
def sites (p : Profile) (w : Nat) : List (Nat × Nat) :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0,3),(3,5),(8,4),(12,2)] ++
      (if w = 1 then [] else [(14,5),(19,7),(26,2)] ++
        (if w = 2 then [] else [(28,5),(33,7),(40,2)] ++
          (if w = 4 then [] else [(42,5)]))) ++
      [(47,3),(50,2),(52,1)]
  | .linuxRV =>
    [(0,4),(4,4),(8,4)] ++
      (if w = 1 then [(30,2),(32,2)] else [(12,2),(14,4)] ++
        (if w = 2 then [(34,2),(36,2)] else [(18,4),(22,4)] ++
          (if w = 4 then [(38,2)] else [(26,2),(28,2)]))) ++
      [(40,4),(44,2),(46,2)]
  | _ =>
    let middle :=
      if w = 1 then [44,48] else [12,16,20] ++
        (if w = 2 then [52,56] else [24,28,32] ++
          (if w = 4 then [60] else [36,40]))
    ([0,4,8] ++ middle ++ [64,68,72]).map (·, 4)

/-- Sail fetches an aligned word even for a compressed instruction. At
    halfword-only alignment it reads two bytes and reads two more for a
    full instruction. The linked RV64 entry is four-byte aligned. -/
def granules (p : Profile) (site : Nat × Nat) : List (Nat × Nat) :=
  let (offset, size) := site
  if p = .linuxRV then
    if offset % 4 = 0 then [(offset,4)]
    else if size = 4 then [(offset,2),(offset+2,2)] else [(offset,2)]
  else [site]

def pcTrace (p : Profile) (k : Key) : List Address :=
  (sites p k.width).map fun (offset, _) => k.entry + BitVec.ofNat 64 offset

def fetches (p : Profile) (k : Key) : List Event :=
  ((sites p k.width).flatMap (granules p)).map fun (offset, size) =>
    ⟨.fetch, k.entry + BitVec.ofNat 64 offset, size⟩

def dataAccesses (p : Profile) (k : Key) : List Event :=
  [⟨.read, k.input, 8⟩, ⟨.write, k.output, 8⟩] ++
    if p.stack = 8 then [⟨.read, k.stack, 8⟩] else []

def Footprint (p : Profile) (k : Key) : Prop :=
  (∀ e ∈ fetches p k, Fits ⟨k.entry, textSize p⟩ e) ∧
  (∀ e ∈ dataAccesses p k, match e.kind with
    | .read => Fits ⟨k.input, 8⟩ e ∨ Fits ⟨k.stack, p.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False)

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (k : Key) : Nat :=
  (pcTrace p k).length * timing.retireCost env +
    ((fetches p k ++ dataAccesses p k).map (timing.cost env)).sum

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  admitted : Load p → State → Prop
  publicKey : Load p → State → Key
  fetched : Load p → State → List Address → State → Prop
  value : State → Address
  bound : ∀ {load s}, admitted load s → (value s).toNat < 2 ^ 62
  memory : State → Memory
  store : State → Address → Memory
  outputBytes : State → State → Nat → Option (BitVec 8)
  status : State → Option Address
  returned : Load p → State → State → Prop

def Machine.All (m : Machine p) (P : (load : Load p) → (s : m.State) →
    m.admitted load s → m.State → Prop) : Prop :=
  ∀ load s pcs t (h : m.admitted load s), m.fetched load s pcs t → P load s h t

def Machine.word (m : Machine p) {load : Load p} {s : m.State} (h : m.admitted load s) : Address :=
  BitVec.ofNat 64 (Quic.Vlen.width (UInt64.ofBitVec (m.value s)) (m.bound h))

def Machine.Output (m : Machine p) {load : Load p} {s : m.State} (h : m.admitted load s) (t : m.State) : Prop :=
  m.memory t = m.store s (m.word h) ∧
    ∀ i, i < 8 → m.outputBytes s t i = some (((m.word h) >>> (8 * i)).setWidth 8)

def Machine.Execution (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ t, m.fetched load s (pcTrace p (m.publicKey load s)) t) ∧
  ∀ load s pcs t, m.admitted load s → m.fetched load s pcs t → pcs.length ≤ 14

def Machine.Trace (m : Machine p) : Prop :=
  ∀ load s pcs t, m.admitted load s → m.fetched load s pcs t →
    pcs = pcTrace p (m.publicKey load s)

def Machine.Requirements (m : Machine p) : Requirements := requirements
  { image := m.image
    loading := LoadPreserved p
    status := m.All fun _ _ _ t => m.status t = some 0
    capacity := m.All fun _ _ _ t => m.status t ≠ some 1
    output := m.All fun _ _ h t => m.Output h t
    independence := m.All fun _ s h t => ∀ v, m.word h = v →
      ∀ i, i < 8 → m.outputBytes s t i = some ((v >>> (8 * i)).setWidth 8)
    rollback := m.All fun _ s _ t => m.status t ≠ some 0 → m.memory t = m.memory s
    commits := m.All fun _ _ h t => m.status t = some 0 ∧ m.Output h t
    footprint := m.All fun load s _ _ => Footprint p (m.publicKey load s)
    abi := m.All fun load s _ t => m.returned load s t
    execution := m.Execution
    trace := m.Trace ∧ ∀ load s other, m.publicKey load s = m.publicKey load other →
      pcTrace p (m.publicKey load s) = pcTrace p (m.publicKey load other) ∧
      fetches p (m.publicKey load s) = fetches p (m.publicKey load other) ∧
      dataAccesses p (m.publicKey load s) = dataAccesses p (m.publicKey load other)
    disclosure := m.All fun load s h t => m.status t = some 0 ∧ m.Output h t ∧
      BitVec.ofNat 64 (m.publicKey load s).width = m.word h
    timing := ∀ timing env load s other, m.publicKey load s = m.publicKey load other →
      duration timing env p (m.publicKey load s) = duration timing env p (m.publicKey load other)
    interaction := m.All fun load s _ _ =>
      ∀ e ∈ dataAccesses p (m.publicKey load s), e.kind = .read ∨ e.kind = .write }

end Quic.Vlen.Registered
