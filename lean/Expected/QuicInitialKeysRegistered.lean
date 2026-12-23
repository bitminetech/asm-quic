import Expected.QuicInitialDeriveRegistered
import Expected.QuicInitialKeysLinked
import Expected.QuicInitialKeysMemory

namespace Quic.InitialKeys.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  childAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each execution either rejects the length or completes the child and returns success. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Targets (slide : Address) :=
  m.childAt (linkedEntry m.profile + slide) = (child m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m slide

def PlacementOK :=
  let p := m.profile
  let d := dispatch p
  let l := child p
  let c := l.callers[0]?.getD ⟨0,[],[],[]⟩
  d.entry = linkedEntry p ∧ d.call.toNat ≥ d.setup.length ∧
    d.instruction.length = (if p.stack = 8 then 3 else if p = .linuxRV then 2 else 4) ∧
    d.setup.isEmpty = false ∧ d.continuation.isEmpty = false ∧
    d.call.toNat + d.instruction.length + d.continuation.length ≤ d.entry.toNat ∧
    d.entry.toNat + m.wrapper.length ≤ l.entry.toNat ∧
    l.callers.length = 2 ∧ c.site.toNat = d.entry.toNat + callSite p ∧
    c.call.length = p.callLength ∧ c.setup.isEmpty = false ∧ c.resume.isEmpty = false ∧
    c.setup.length ≤ callSite p ∧
    callSite p + c.call.length + c.resume.length ≤ m.wrapper.length ∧
    (m.wrapper.drop (callSite p - c.setup.length)).take
      (c.setup.length + c.call.length + c.resume.length) = c.setup ++ c.call ++ c.resume

def Samples :=
  let q := Quic.InitialDerive.Registered.sample
  Quic.InitialDerive.Buffers 0x20000 m.depth q ∧
  ∀ len : BitVec 64, ∀ b : BitVec 8,
    let data := Quic.InitialDerive.input q 20 (fun _ => b)
    data.length = 20 ∧ data ≠ Quic.InitialDerive.input q 20 (fun _ => b+1) ∧
    (len.toNat ≤ 20 → (reference len.toNat data).1 = 0 ∧
      (reference len.toNat data).2.length = 96) ∧
    (20 < len.toNat → reference len.toNat data = (2,[]))

def Limits := m.depth ≤ 2160 ∧ m.depth % 16 = 0 ∧
  (∀ base s, m.entry base s → m.count s < 2^64) ∧
  ∀ n, m.budget n ≤ 786000

def requirements : Requirements := Quic.Put24.Contract.requirements {
  image := m.wrapper
  loading := Relocated m ∧ PlacementOK m
  status := Total m
  capacity := Limits m ∧ Samples m
  output := Total m
  independence := Total m ∧ Paired m
  rollback := Total m
  commits := Total m
  footprint := Total m ∧ Limits m
  abi := Total m
  execution := Total m ∧ Limits m
  trace := Paired m
  disclosure := Paired m ∧ Total m
  timing := Timing m
  interaction := Relocated m ∧ Total m
}

end Quic.InitialKeys.Registered
