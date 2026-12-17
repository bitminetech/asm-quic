import Expected.QuicShellTimePath
import Expected.QuicShellNowModel

namespace Quic.ShellTime
open Quic.Baseline
open Quic.Winsock (Arch)
open Quic.Put24.Contract (Load)

def caller : Routine → ShellNow.Caller
  | .clock => .clock
  | .wait => .wait

def childReserve (b : Arch) := ShellNow.frameSize b + b.profile.stack

def Key.child (p : Key) (r : Routine) (b : Arch) : ShellNow.Key :=
  let a := b.profile
  let m := ShellNow.image b
  { caller := caller r
    entry := (image r a).counter + p.slide
    stub := fun q => (m.native q).thunk + p.slide
    slot := fun q => (m.native q).iat + p.slide
    api := fun q => if q = .counter then p.counterAPI else p.frequencyAPI
    ret := plus ((m.site (caller r)).caller + p.slide) a.callLength
    sp := p.frame r a - BitVec.ofNat 64 a.stack
    output := if r = .clock then p.arg else
      plus (p.frame r a) (match b with | .arm => 96 | .x86 => 48)
    reserve := p.reserve - childReserve b }

/-- The loader supplies the counter adapter and resolves both imports at the
    same slide as the parent. Incoming register values are proved at the call. -/
structure CounterImage (b : Arch) (r : Routine) (p : Key) (l : Load b.profile)
    (mem : Address → BitVec 8) : Prop where
  slide : l.slide = p.slide
  geometry : ShellNow.Geometry b (p.child r b)
  linked : ShellNow.Linked (a := b) l (p.child r b) mem
  depth : childReserve b ≤ p.reserve
  returns : ¬ (p.child r b).localCode b p.ret
  outside : ∀ q, (p.child r b).api q ≠ p.ret
  code : ∀ v, (p.child r b).localCode b v → ¬ (p.stack r b.profile).Contains v
  slots : ∀ q v, ((p.child r b).slotRegion q).Contains v → ¬ (p.stack r b.profile).Contains v
  later : ∀ v, (p.child r b).localCode b v ∨
      (∃ q, ((p.child r b).slotRegion q).Contains v) →
      ¬ (p.buffer r).Contains v

def CounterRun {b : Arch} (m : ShellNow.Model b) (p : ShellNow.Key)
    (s : m.CPU) (ans : Answer) (t : m.CPU) : Prop :=
  ∃ h, ans = .counter (ShellNow.History.sample h) ∧ m.Run p s h t

end Quic.ShellTime
