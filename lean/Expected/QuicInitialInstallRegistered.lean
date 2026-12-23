import Expected.QuicInitialDeriveRegistered
import Expected.QuicInitialInstallLinked
import Expected.QuicInitialInstallMemory

namespace Quic.InitialInstall.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  childAt : Address → Address
  copyAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Installation returns with both records and both availability flags committed. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Targets (slide : Address) :=
  let l := linkMap m.profile
  m.childAt (l.entry + slide) = (Quic.InitialDerive.Registered.linkMap m.profile).entry + slide ∧
  m.copyAt (l.entry + slide) = (Quic.HkdfExtract.Registered.linkMap m.profile).copyEntry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m slide

def offsets (p : Profile) : List Nat × List Nat :=
  if p.stack = 8 then ([25,111,206],[2593,4097,21873]) else
  if p = .linuxRV then ([32,84,174],[1976,3336,18110]) else
    ([40,104,212],[2400,3936,21156])

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let c := offsets m.profile
  let src := Quic.HkdfExtract.Registered.linkMap m.profile
  let child := Quic.InitialDerive.Registered.linkMap m.profile
  l.calls.map (fun r => r.site.toNat) = c.1.map (l.entry.toNat + ·) ∧
    l.callers.map (fun r => r.site.toNat) = c.2.map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ src.copyEntry.toNat ∧ src.copyEntry.toNat + 128 ≤ child.entry.toNat ∧
    child.entry.toNat + (Quic.InitialDerive.Registered.fetchImage m.profile).length ≤ l.entry.toNat ∧
    l.entry.toNat + m.wrapper.length ≤ l.entry.toNat + (c.2.headD 0) ∧
    l.entry.toNat + c.2.getLast?.getD 0 + 16 ≤ 2^64

def sample (i : Nat) : Args := ⟨0x10000,0x10000 + BitVec.ofNat 64 i,0x12000⟩

def Samples :=
  (∀ i ∈ [104,232,4096], Buffers 0x20000 m.depth (sample i)) ∧
  ∀ n ≤ 20, ∀ b : BitVec 8, ∀ r : Address, r = 0 ∨ r = 1 →
    let q := Quic.InitialDerive.Registered.sample
    let data := Quic.InitialDerive.input q n (fun _ => b)
    let x : Input := ⟨r,data,0⟩
    Valid x ∧ (n ≠ 0 → data ≠ Quic.InitialDerive.input q n (fun _ => b+1)) ∧
      (reference x).keys.length = 96 ∧ (reference x).flags &&& 3 = 3

def Limits := m.depth ≤ 2272 ∧ m.depth % 16 = 0 ∧
  (∀ base s, m.entry base s → m.count s ≤ 20) ∧
  ∀ n ≤ 20, m.budget n ≤ 786000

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

end Quic.InitialInstall.Registered
