import Expected.QuicInitialDeriveRegistered
import Expected.QuicHpCoreLinked
import Expected.QuicHpCoreOutcome

namespace Quic.HpCore.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  childAt : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Successful calls return the entire header mask and preserve unowned memory. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def aesEntry : Profile → Address
  | .linuxX86 => 0x24cc50
  | .windowsX86 => 0x14000a700
  | .macosX86 => 0x10001cad0
  | .linuxArm => 0x25aef0
  | .windowsArm => 0x14000acb0
  | .macosArm => 0x10001be10
  | .linuxRV => 0x5c440

def Targets (slide : Address) :=
  m.childAt ((linkMap m.profile).entry + slide) = aesEntry m.profile + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m slide

def offsets (p : Profile) : List Nat × List Nat :=
  if p.stack = 8 then ([107],[841,1214]) else
  if p = .linuxRV then ([72],[826,1254]) else ([108],[916,1368])

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let c := offsets m.profile
  let child := (aesEntry m.profile).toNat
  l.calls.map (fun r => r.site.toNat) = c.1.map (l.entry.toNat + ·) ∧
    l.callers.map (fun r => r.site.toNat) = c.2.map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ min child l.entry.toNat ∧ child + 8192 ≤ 2^64 ∧
    (child + 8192 ≤ l.entry.toNat ∨ l.entry.toNat + (c.2.getLast?.getD 0) + 16 ≤ child) ∧
    l.entry.toNat + m.wrapper.length ≤ l.entry.toNat + (c.2.headD 0) ∧
    l.entry.toNat + c.2.getLast?.getD 0 + 16 ≤ 2^64

def exampleArgs (i : Nat) : Args := ⟨0x10000,0x10000 + BitVec.ofNat 64 i,0x12000⟩

def Samples :=
  (∀ i ∈ [0,8,16,24], Buffers 0x20000 m.depth (exampleArgs i)) ∧
  ∀ (key sample : Vector UInt8 16),
    (Vector.ofFn fun (i : Fin 5) => (Quic.HpMask.block key sample)[i.val]'(by omega)) =
      Quic.HpMask.pinnedAesHeaderMask key sample ∧
    Quic.HpMask.firstCtrBlock key sample (Vector.replicate 16 0) = Quic.HpMask.block key sample

def Limits := m.depth ≤ 1696 ∧ m.depth % 16 = 0 ∧ m.budget ≤ 4000053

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

end Quic.HpCore.Registered
