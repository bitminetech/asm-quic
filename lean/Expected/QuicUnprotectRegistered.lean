import Expected.QuicInitialDeriveRegistered
import Expected.QuicUnprotectLinked
import Expected.QuicUnprotectMemory
import Expected.QuicHpCoreLinked

namespace Quic.Unprotect.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  childAt : Address → Address
  copyAt : Address → Address
  maskAt : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Both outcomes include the full packet and frame postcondition. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def maskEntry : Profile → Address
  | .linuxX86 => 0x23a6c0
  | .windowsX86 => 0x140014d90
  | .macosX86 => 0x10000a540
  | .linuxArm => 0x248eb0
  | .windowsArm => 0x1400133b0
  | .macosArm => 0x100009dd0
  | .linuxRV => 0x4ccb0

def Targets (slide : Address) :=
  let l := linkMap m.profile
  m.childAt (l.entry + slide) = (Quic.HpCore.Registered.linkMap m.profile).entry + slide ∧
  m.copyAt (l.entry + slide) = (Quic.HkdfExtract.Registered.linkMap m.profile).copyEntry + slide ∧
  m.maskAt (l.entry + slide) = maskEntry m.profile + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m slide

def offsets (p : Profile) : List Nat × List Nat :=
  if p.stack = 8 then ([110,158,242],[1699,53175]) else
  if p = .linuxRV then ([88,166,272],[1626,43900]) else ([112,184,272],[1952,52152])

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let c := offsets m.profile
  let child := (Quic.HpCore.Registered.linkMap m.profile).entry.toNat
  let copy := (Quic.HkdfExtract.Registered.linkMap m.profile).copyEntry.toNat
  let mask := (maskEntry m.profile).toNat
  l.calls.map (fun r => r.site.toNat) = c.1.map (l.entry.toNat + ·) ∧
    l.callers.map (fun r => r.site.toNat) = c.2.map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ copy ∧ copy + 56 ≤ child ∧ child + 156 ≤ mask ∧ mask + 68 ≤ l.entry.toNat ∧
    l.entry.toNat + m.wrapper.length ≤ l.entry.toNat + (c.2.headD 0) ∧
    l.entry.toNat + c.2.getLast?.getD 0 + 16 ≤ 2^64

def exampleArgs (off len : Address) : Args := ⟨0x10000,0x11000,off,len,0x12000⟩

def Samples :=
  (∀ off len : Address, len.toNat ≤ 64 → Buffers 0x20000 m.depth (exampleArgs off len)) ∧
  (exampleArgs 0 20).fits ∧ (exampleArgs 4 24).fits ∧ (exampleArgs 5 25).fits ∧
  (exampleArgs 4 24).source.toNat % 8 = 0 ∧ (exampleArgs 5 25).source.toNat % 8 ≠ 0 ∧
  ¬(exampleArgs 0 19).fits ∧ ¬(exampleArgs 5 24).fits ∧ ¬(exampleArgs 0xffffffffffffffff 64).fits

def Limits := m.depth ≤ 1824 ∧ m.depth % 8 = 0 ∧ m.budget ≤ 4000500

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

end Quic.Unprotect.Registered
