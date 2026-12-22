import Expected.QuicSendVNLinked
import Expected.QuicSendVNGeometry
import Expected.QuicRandomLinked

namespace Quic.SendVN.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  sha : List UInt8
  copy : List UInt8
  copyAt : Address → Address
  destination : Address → Address
  depth : Nat
  actionAt : Address → Address
  randomAt : Address → Address
  actionCode : List UInt8
  hashSteps : Nat → Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Run includes the fetched VN path, the reservation and all nested executions,
the full reference effect, register restoration and the finite trace bounds. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Limits := m.depth ≤ 864 ∧ m.hashSteps 40 ≤ 16000
def child (p : Profile) := (Quic.TlsHash.Registered.linked p).child

def callOffset (p : Profile) := if p.stack = 8 then 69 else if p = .linuxRV then 64 else 80

def Relocated :=
  let l := linkMap m.profile
  LoadPreserved m.profile ∧ (∀ slide, m.destination (l.entry + slide) = child m.profile + slide) ∧
    (∀ slide, m.copyAt (l.entry + slide) = l.copyEntry + slide) ∧
    (∀ slide, m.randomAt (l.entry + slide) = l.randomEntry + slide) ∧
    (∀ slide, m.actionAt (l.entry + slide) = l.actionEntry + slide) ∧
    ActionLink m.profile (m.actionAt l.entry) (l.entry + BitVec.ofNat 64 (callOffset m.profile))

def PlacementOK :=
  let l := linkMap m.profile
  let sha := child m.profile
  let sp := 0x20000 + m.profile.stack
  0x11000 + 144 ≤ sp - m.depth ∧ sp + 8 ≤ l.copyEntry.toNat ∧ sp + 8 ≤ sha.toNat ∧
    sha.toNat % 8 = 0 ∧ l.copyEntry.toNat + m.copy.length ≤ l.randomEntry.toNat ∧
    l.randomEntry.toNat + (Quic.Random.Registered.fetchImage m.profile).length ≤ l.actionEntry.toNat ∧
    l.actionEntry.toNat + m.actionCode.length ≤ l.entry.toNat ∧
    (l.entry.toNat + m.wrapper.length ≤ sha.toNat ∨ sha.toNat + m.sha.length ≤ l.copyEntry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64 ∧ sha.toNat + m.sha.length ≤ 2^64 ∧
    l.actionEntry = Quic.Action.Registered.linkedEntry m.profile ∧
    l.action.site ∈ Quic.Action.Registered.linkedCalls m.profile ∧
    l.action.site = l.entry + BitVec.ofNat 64 (callOffset m.profile) ∧
    l.randomEntry = (Quic.Random.Registered.linkMap m.profile).entry ∧
    l.random.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 196 else if m.profile = .linuxRV then 184 else 228) ∧
    l.route.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 149 else if m.profile = .linuxRV then 118 else 152) ∧
    l.source.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 261 else if m.profile = .linuxRV then 248 else 292) ∧
    l.destination.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 330 else if m.profile = .linuxRV then 332 else 392) ∧
    l.incoming.call.length = m.profile.callLength

def sample (b : UInt8) (d s n : Nat) : Input :=
  ⟨List.replicate d b,List.replicate s b,List.replicate 40 b,List.replicate 32 b,
    0xffffffffffffffff,24+n,0⟩

/-- Both capacity branches for each length pair and distinct private key material. -/
def Inputs :=
  ∀ d ≤ 20, ∀ s ≤ 20, ∀ b : UInt8,
    let n := actionSize d s
    let x := sample b d s n
    let y := sample b d s (n-1)
    Admitted x ∧ Admitted y ∧ (reference x).count = n ∧
    (reference x).appended.length = n ∧ (reference x).counter = 0 ∧
    reference y = ⟨0,y.counter,[]⟩ ∧ x.key ≠ (sample (b+1) d s n).key

def requirements : Requirements := Quic.Put24.Contract.requirements {
  image := m.wrapper
  loading := Relocated m ∧ PlacementOK m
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

end Quic.SendVN.Registered
