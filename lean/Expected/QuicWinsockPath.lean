import Expected.QuicWinsockImage
import Expected.QuicHeapFreeContract

namespace Quic.Winsock
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)

def frameSize : Arch → Service → Nat
  | .arm, .startup => 432
  | .arm, .reset => 48
  | .x86, .startup => 456
  | .x86, .reset => 88

def Key.frame (p : Key) (a : Arch) (k : Service) :=
  p.sp - BitVec.ofNat 64 (frameSize a k)

def Key.body (p : Key) (a : Arch) (k : Service) : Region := ⟨p.entry,(image a k).code.length⟩
def Key.bridge (p : Key) (a : Arch) (k : Service) : Region := ⟨p.stub,(image a k).stub.length⟩
def Key.slotRegion (p : Key) : Region := ⟨p.slot,8⟩
def Key.stack (p : Key) (a : Arch) (k : Service) : Region :=
  ⟨p.frame a k - BitVec.ofNat 64 (p.reserve + a.profile.stack),
   p.reserve + a.profile.stack + frameSize a k⟩
def Key.inSlot (p : Key) : Region := ⟨p.input,8⟩
def Key.outSlot (p : Key) : Region := ⟨p.output,8⟩
def Key.saved (p : Key) (a : Arch) : Region := ⟨p.sp,a.profile.stack⟩
def Key.localCode (p : Key) (a : Arch) (k : Service) (pc : Address) :=
  (p.body a k).Contains pc ∨ (p.bridge a k).Contains pc
def Key.changes (p : Key) (a : Arch) (k : Service) (v : Address) :=
  (p.stack a k).Contains v ∨ (k = .reset ∧ p.outSlot.Contains v)

structure Geometry (a : Arch) (k : Service) (p : Key) : Prop where
  low : frameSize a k + a.profile.stack + p.reserve ≤ p.sp.toNat
  high : (p.saved a).Valid
  align : p.sp.toNat % 16 = a.profile.stack
  code : (p.body a k).Valid
  stub : (p.bridge a k).Valid
  slot : p.slotRegion.Valid
  separate : (p.body a k).Disjoint (p.bridge a k)
  returns : ¬ p.localCode a k p.ret
  external : ¬ p.localCode a k p.api
  distinct : p.api ≠ p.ret
  protectedCode : ∀ v, p.localCode a k v → ¬ p.changes a k v
  protectedSlot : ∀ v, p.slotRegion.Contains v → ¬ p.changes a k v
  protectedReturn : ∀ v, (p.saved a).Contains v → ¬ p.changes a k v
  arguments : k = .reset → p.inSlot.Valid ∧ p.outSlot.Valid ∧
    p.input.toNat % 8 = 0 ∧ p.output.toNat % 8 = 0 ∧
    p.outSlot.Disjoint (p.stack a k) ∧ ∀ v, p.inSlot.Contains v → ¬ p.changes a k v

def Safe (a : Arch) (k : Service) (p : Key) (ev : Event) :=
  (inside (p.body a k) ev.pc ev.width ∨ inside (p.bridge a k) ev.pc ev.width) ∧
    ∀ op ∈ ev.data, match op with
    | (.read,v,n) => inside (p.stack a k) v n ∨ inside p.slotRegion v n ∨
        inside (p.saved a) v n ∨ (k = .reset ∧ inside p.inSlot v n)
    | (.write,v,n) => inside (p.stack a k) v n ∨ (k = .reset ∧ inside p.outSlot v n)

structure Engine (S : Type) where
  pc : S → Address
  step : S → Option (Event × S)

variable {S : Type}

inductive Segment (eng : Engine S) (p : Key) : S → List Event → S → Prop where
  | stop (s : S) (gate : eng.pc s = p.api ∨ eng.pc s = p.ret) : Segment eng p s [] s
  | next {s u t : S} {es : List Event} {ev : Event}
      (localPC : eng.pc s ≠ p.api ∧ eng.pc s ≠ p.ret)
      (run : eng.step s = some (ev,u)) (tail : Segment eng p u es t) :
      Segment eng p s (ev::es) t

end Quic.Winsock
