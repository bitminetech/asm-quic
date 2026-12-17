import Expected.QuicShellNowImage

namespace Quic.ShellNow
open Quic.Baseline
open Quic.Winsock (Arch Engine)
open Quic.HeapFree.Registered (Event inside)

def frameSize : Arch → Nat
  | .arm => 48
  | .x86 => 56

def Key.frame (p : Key) (a : Arch) := p.sp - BitVec.ofNat 64 (frameSize a)
def Key.body (p : Key) (a : Arch) : Region := ⟨p.entry,(image a).code.length⟩
def Key.bridge (p : Key) (a : Arch) (q : Query) : Region :=
  ⟨p.stub q,((image a).native q).stub.length⟩
def Key.slotRegion (p : Key) (q : Query) : Region := ⟨p.slot q,8⟩
def Key.stack (p : Key) (a : Arch) : Region :=
  ⟨p.frame a - BitVec.ofNat 64 (p.reserve + a.profile.stack),
   p.reserve + a.profile.stack + frameSize a⟩
def Key.outSlot (p : Key) : Region := ⟨p.output,8⟩
def Key.saved (p : Key) (a : Arch) : Region := ⟨p.sp,a.profile.stack⟩
def Key.localCode (p : Key) (a : Arch) (pc : Address) :=
  (p.body a).Contains pc ∨ ∃ q, (p.bridge a q).Contains pc
def Key.changes (p : Key) (a : Arch) (v : Address) :=
  (p.stack a).Contains v ∨ p.outSlot.Contains v

structure Geometry (a : Arch) (p : Key) : Prop where
  low : frameSize a + a.profile.stack + p.reserve ≤ p.sp.toNat
  high : (p.saved a).Valid
  align : p.sp.toNat % 16 = a.profile.stack
  code : (p.body a).Valid
  stub : ∀ q, (p.bridge a q).Valid
  slot : ∀ q, (p.slotRegion q).Valid
  separate : ∀ q, (p.body a).Disjoint (p.bridge a q)
  thunks : (p.bridge a .counter).Disjoint (p.bridge a .frequency)
  returns : ¬ p.localCode a p.ret
  external : ∀ q, ¬ p.localCode a (p.api q)
  distinct : ∀ q, p.api q ≠ p.ret
  imports : p.api .counter ≠ p.api .frequency
  protectedCode : ∀ v, p.localCode a v → ¬ p.changes a v
  protectedSlot : ∀ q v, (p.slotRegion q).Contains v → ¬ p.changes a v
  protectedReturn : ∀ v, (p.saved a).Contains v → ¬ p.changes a v
  outValid : p.outSlot.Valid
  outAlign : p.output.toNat % 8 = 0
  disjoint : p.outSlot.Disjoint (p.stack a)

def Safe (a : Arch) (p : Key) (ev : Event) :=
  (inside (p.body a) ev.pc ev.width ∨ ∃ q, inside (p.bridge a q) ev.pc ev.width) ∧
    ∀ op ∈ ev.data, match op with
    | (.read,v,n) => inside (p.stack a) v n ∨ (∃ q, inside (p.slotRegion q) v n) ∨
        inside (p.saved a) v n
    | (.write,v,n) => inside (p.stack a) v n ∨ inside p.outSlot v n

def Key.gate (p : Key) (v : Address) := v = p.ret ∨ ∃ q, v = p.api q

inductive Segment {S : Type} (eng : Engine S) (p : Key) : S → List Event → S → Prop where
  | stop (s : S) (gate : p.gate (eng.pc s)) : Segment eng p s [] s
  | next {s u t : S} {es : List Event} {ev : Event}
      (localPC : ¬ p.gate (eng.pc s))
      (run : eng.step s = some (ev,u)) (tail : Segment eng p u es t) :
      Segment eng p s (ev::es) t

end Quic.ShellNow
