import Expected.QuicKeyUpdateRegistered
import Expected.QuicMaybeKeyUpdateLinked
import Expected.QuicMaybeKeyUpdateMemory

namespace Quic.MaybeKeyUpdate.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  rotation : Quic.KeyUpdate.Registered.Model
  updateAt : Address → Address
  timerAt : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run returns either directly or after key rotation and phase start. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Targets (l : LinkMap) (slide : Address) :=
  m.updateAt (l.entry + slide) = (Quic.KeyUpdate.Registered.linkMap m.profile).entry + slide ∧
  m.timerAt (l.entry + slide) = l.timer + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) (b : Nat) : List Nat :=
  if p.stack = 8 then [b+79,b+94,b-13] else
  if p = .linuxRV then [b+102,b+112,b-36] else [b+128,b+140,b-24]

def ptoProfile : Profile → Quic.PTOPeriod.Linked.Profile
  | .linuxX86 => .linuxX86
  | .linuxArm => .linuxArm
  | .linuxRV => .linuxRV
  | .macosX86 => .macosX86
  | .macosArm => .macosArm
  | .windowsX86 => .windowsX86
  | .windowsArm => .windowsArm

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  Quic.KeyUpdate.Registered.PlacementOK m.rotation ∧ m.rotation.profile = m.profile ∧
    m.depth = m.rotation.depth + (if m.profile.stack = 8 then 16 else if m.profile = .linuxRV then 112 else 96) ∧
    l.timer = (Quic.PhaseStart.Linked.sites (ptoProfile m.profile)).timer ∧
    l.calls.length = 2 ∧ l.callers.length = 1 ∧
    rows.map (fun r => r.site.toNat) = offsets m.profile l.entry.toNat ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ l.entry.toNat ∧ l.entry.toNat + m.wrapper.length ≤ l.timer.toNat

def fixture (active : Bool) (b : BitVec 8) : Quic.ExpandLabel.Reader := fun a =>
  let i := a.toNat
  if i = 65544 && active then 2 else if i = 65608 then 8 else
  if 67544 ≤ i ∧ i < 67552 then 255 else
  if i = 67552 ∨ i = 69832 then 1 else if i = 67368 then b else 0

def Samples :=
  Quic.KeyUpdate.Registered.Samples m.rotation ∧ Bounds 0x20000 m.depth 0x10000 0x11000 ∧
  ∀ active : Bool, let p := Quic.KeyUpdate.Registered.sample m.rotation
    let g := gate p.conn 0x11000 (fixture active 0)
    let c := clock p.conn 0x11000 (fixture active 0)
    let x := Quic.KeyUpdate.input p (fixture active 0)
    let y := Quic.KeyUpdate.input p (fixture active 1)
    g = gate p.conn 0x11000 (fixture active 1) ∧ c = clock p.conn 0x11000 (fixture active 1) ∧
    Quic.KeyUpdate.Valid x ∧ Quic.KeyUpdate.Valid y ∧ x.client ≠ y.client ∧
    (reference g c x).isSome = active ∧ (reference g c y).isSome = active

def Limits := m.depth ≤ 2096 ∧ m.depth % 16 = 0 ∧ m.budget ≤ 860000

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

end Quic.MaybeKeyUpdate.Registered
