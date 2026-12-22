import Expected.QuicMessageHashMemory
import Expected.QuicTlsHashRegistered

namespace Quic.MessageHash.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  child : Quic.TlsHash.Registered.Model
  destination : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  count : Guest → Nat
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- The registered run follows the call into the TLS hash implementation
and the SHA core, then returns with the exact synthetic message and frame. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Limits := ∀ base s, m.entry base s →
  m.count s ≤ 7440 ∧ 728 + m.count s ≤ 8168 ∧ m.budget (m.count s) ≤ 610000

def Relocated :=
  let p := m.child.profile
  LoadPreserved p ∧ ∀ slide,
    m.destination ((linkMap p).entry + slide) = (Quic.TlsHash.Registered.linked p).entry + slide

def hashOffset : Profile → Nat
  | .linuxRV => 30
  | .linuxArm | .windowsArm | .macosArm => 32
  | _ => 17

def copyOffset : Profile → Nat
  | .linuxRV => 86
  | .linuxArm | .windowsArm | .macosArm => 104
  | _ => 99

/-- One placement for the active wrapper, hash caller, SHA, TLS object and stack. -/
def Geometry :=
  let p := m.child.profile
  let l := linkMap p
  let h := Quic.TlsHash.Registered.linked p
  let sp := 0x20000 + p.stack
  let stop := l.entry.toNat + (fetchImage p).length
  Quic.TlsHash.Registered.Geometry m.child ∧
    m.depth = m.child.depth + (if p = .linuxRV then 128 else 112) ∧
    m.depth ≤ 720 ∧ 0x10000 + 8168 ≤ sp - m.depth ∧ sp + 8 ≤ l.entry.toNat ∧
    h.entry.toNat + m.child.wrapper.length ≤ l.entry.toNat ∧
    (stop ≤ h.child.toNat ∨ h.child.toNat + m.child.sha.length ≤ l.entry.toNat) ∧
    stop ≤ 2^64 ∧ l.incoming.length = 2 ∧
    l.hash.site.toNat = l.entry.toNat + hashOffset p ∧
    l.copySite.site.toNat = l.entry.toNat + copyOffset p ∧
    (h.incoming[3]?).map (fun e => (e.site,e.call)) = some (l.hash.site,l.hash.call)

def Inputs :=
  Quic.TlsHash.Registered.Inputs ∧
  ∀ data : ByteArray, data.size ≤ 7440 →
    (replace data).length = 36 ∧ 24 + (replace data).length ≤ 7464 ∧
    616 + (hashed data).length ≤ 704 ∧ 720 + lengthWord.length = 728

def requirements : Requirements := Quic.Put24.Contract.requirements {
  image := fetchImage m.child.profile
  loading := Relocated m ∧ Geometry m
  status := Total m
  capacity := Limits m ∧ Inputs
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

end Quic.MessageHash.Registered
