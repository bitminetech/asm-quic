import Proofs.QuicShellTimeCounter

namespace Quic.ShellTime
open Quic.Baseline
open Quic.Winsock (Arch)
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)

variable {p : Key} {r : Routine} {b : Arch}
  {l h : Load b.profile} {m z : Address → BitVec 8}

def childOffset (r : Routine) : Arch → Nat
  | .arm => 40
  | .x86 => if r = .clock then 20 else 25

theorem childCall (e : Linked r l p m) (c : CounterImage b r p h m) :
    h.actualCall = plus p.entry (childOffset r b) := by
  rw [h.callIdentity,c.linked.caller,c.slide,e.actual,l.entryIdentity,e.entry,e.slide]
  change ((ShellNow.image b).site (caller r)).caller + l.slide = _
  have base : ((ShellNow.image b).site (caller r)).caller =
      plus (image r b.profile).entry (childOffset r b) := by
    cases r <;> cases b <;> rfl
  rw [base]
  unfold plus;ac_rfl

theorem childRet (e : Linked r l p m) (c : CounterImage b r p h m) :
    (p.child r b).ret = plus p.entry (childOffset r b + b.profile.callLength) := by
  rw [c.linked.target,childCall e c]
  unfold Quic.Winsock.plus plus;rw [BitVec.ofNat_add,BitVec.add_assoc]

theorem childStack (g : Geometry r b.profile p) (depth : childReserve b ≤ p.reserve)
    {v n} (hit : inside ((p.child r b).stack b) v n) :
    inside (p.stack r b.profile) v n := by
  have low := g.low
  have room := g.frame_nat
  have total := g.stack_nat
  change _ + (p.reserve + b.profile.stack + frameSize r b.profile) = _ at total
  unfold childReserve at depth
  have sp : (p.child r b).sp.toNat = (p.frame r b.profile).toNat - b.profile.stack :=
    sub_fit _ (by omega)
  have frame : ((p.child r b).frame b).toNat =
      (p.child r b).sp.toNat - ShellNow.frameSize b := sub_fit _ (by omega)
  have reserve : (p.child r b).reserve =
      p.reserve - (ShellNow.frameSize b + b.profile.stack) := rfl
  have base : ((p.child r b).stack b).base.toNat =
      ((p.child r b).frame b).toNat - ((p.child r b).reserve + b.profile.stack) :=
    sub_fit _ (by omega)
  have size : ((p.child r b).stack b).size =
      (p.child r b).reserve + b.profile.stack + ShellNow.frameSize b := rfl
  unfold inside at hit ⊢
  rw [g.stack_nat]
  omega

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem CounterImage.move (g : Geometry r b.profile p) (e : Linked r l p m)
    (c : CounterImage b r p h m)
    (frame : ∀ v, ¬ (p.stack r b.profile).Contains v → z v = m v) :
    ShellNow.Linked (a := b) h (p.child r b) z := by
  let key := p.child r b
  let site := (ShellNow.image b).site key.caller
  let d := childOffset r b
  have bounds : site.setup.length ≤ d ∧ 0 < site.setup.length ∧
      d + site.callBytes.length ≤ (image r b.profile).code.length ∧
      d + b.profile.callLength + site.continuation.length ≤ (image r b.profile).code.length ∧
      0 < site.callBytes.length ∧ 0 < site.continuation.length := by
    change ((ShellNow.image b).site (caller r)).setup.length ≤ childOffset r b ∧
      0 < ((ShellNow.image b).site (caller r)).setup.length ∧
      childOffset r b + ((ShellNow.image b).site (caller r)).callBytes.length ≤ (image r b.profile).code.length ∧
      childOffset r b + b.profile.callLength + ((ShellNow.image b).site (caller r)).continuation.length ≤ (image r b.profile).code.length ∧
      0 < ((ShellNow.image b).site (caller r)).callBytes.length ∧
      0 < ((ShellNow.image b).site (caller r)).continuation.length
    cases r <;> cases b <;> decide
  have parent {a : Address} {bs : List UInt8}
      (seen : Winsock.reads m a bs) (hit : inside (p.body r b.profile) a bs.length) :
      Winsock.reads z a bs := by
    intro i hi
    exact (frame _ (g.protectedCode _ (.inl (offset_in g.code hit hi))).1).trans (seen i hi)
  have child {a : Address} {bs : List UInt8} (seen : Winsock.reads m a bs)
      (valid : (Region.mk a bs.length).Valid)
      (hit : ∀ v, (Region.mk a bs.length).Contains v → key.localCode b v) :
      Winsock.reads z a bs := by
    intro i hi
    exact (frame _ (c.code _ (hit _ (offset_in valid
      (show inside ⟨a,bs.length⟩ a bs.length from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)))).trans (seen i hi)
  have eq : h.actualCall = plus p.entry d := childCall e c
  have link := c.linked
  refine ⟨link.entry,link.caller,link.actual,link.target,link.stub,link.slot,
    parent link.setup ?_,parent link.call ?_,parent link.next ?_,
    child link.body c.geometry.code (fun _ => Or.inl),?_⟩
  · change inside _ (h.actualCall - BitVec.ofNat 64 site.setup.length) site.setup.length
    have sub : h.actualCall - BitVec.ofNat 64 site.setup.length =
        plus p.entry (d-site.setup.length) := by
      rw [eq,plus,plus]
      have add := BitVec.ofNat_add (n := 64) (x := d-site.setup.length) (y := site.setup.length)
      rw [Nat.sub_add_cancel bounds.1] at add
      rw [add,← BitVec.add_assoc,BitVec.add_sub_cancel]
    rw [sub]
    exact inside_offset g.code (by change _ ≤ (image r b.profile).code.length;omega) bounds.2.1
  · rw [eq]
    exact inside_offset g.code bounds.2.2.1 bounds.2.2.2.2.1
  · rw [childRet e c]
    exact inside_offset g.code bounds.2.2.2.1 bounds.2.2.2.2.2
  · intro q
    exact child (link.veneer q) (c.geometry.stub q) (fun _ hv => .inr ⟨q,hv⟩)

end Quic.ShellTime
