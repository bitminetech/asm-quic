import Expected.QuicShellFcntlImage
import Expected.QuicHeapFreeContract

namespace Quic.ShellFcntl
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)

def frameSize : Arch → Nat
  | .arm => 32
  | .x86 => 8

def Key.frame (p : Key) (a : Arch) :=
  p.sp - BitVec.ofNat 64 (frameSize a)

def Key.body (p : Key) (a : Arch) : Region := ⟨p.entry,(image a).code.length⟩
def Key.bridge (p : Key) (a : Arch) : Region := ⟨p.stub,(image a).stub.length⟩
def Key.slotRegion (p : Key) : Region := ⟨p.slot,8⟩
def Key.stack (p : Key) (a : Arch) : Region :=
  ⟨p.frame a - BitVec.ofNat 64 (p.reserve + a.profile.stack),
   p.reserve + a.profile.stack + frameSize a⟩
def Key.inSlot (p : Key) : Region := ⟨p.input,24⟩
def Key.outSlot (p : Key) : Region := ⟨p.output,8⟩
def Key.saved (p : Key) (a : Arch) : Region := ⟨p.sp,a.profile.stack⟩
def Key.localCode (p : Key) (a : Arch) (pc : Address) :=
  (p.body a).Contains pc ∨ (p.bridge a).Contains pc
def Key.changes (p : Key) (a : Arch) (v : Address) :=
  (p.stack a).Contains v ∨ p.outSlot.Contains v ∨ p.slotRegion.Contains v

structure Geometry (a : Arch) (p : Key) : Prop where
  low : frameSize a + a.profile.stack + p.reserve ≤ p.sp.toNat
  high : (p.saved a).Valid
  align : p.sp.toNat % 16 = a.profile.stack
  code : (p.body a).Valid
  stub : (p.bridge a).Valid
  slot : p.slotRegion.Valid
  separate : (p.body a).Disjoint (p.bridge a)
  returns : ¬ p.localCode a p.ret
  external : ¬ p.localCode a p.api
  distinct : p.api ≠ p.ret
  protectedCode : ∀ v, p.localCode a v → ¬ p.changes a v
  protectedSlot : ∀ v, p.slotRegion.Contains v → ¬ (p.stack a).Contains v ∧ ¬ p.outSlot.Contains v
  protectedReturn : ∀ v, (p.saved a).Contains v → ¬ p.changes a v
  arguments : p.inSlot.Valid ∧ p.outSlot.Valid ∧
    p.input.toNat % 8 = 0 ∧ p.output.toNat % 8 = 0 ∧
    p.outSlot.Disjoint (p.stack a) ∧ ∀ v, p.inSlot.Contains v → ¬ p.changes a v

def Safe (a : Arch) (p : Key) (ev : Event) :=
  (inside (p.body a) ev.pc ev.width ∨ inside (p.bridge a) ev.pc ev.width) ∧
    ∀ op ∈ ev.data, match op with
    | (.read,v,n) => inside (p.stack a) v n ∨ inside p.slotRegion v n ∨
        inside (p.saved a) v n ∨ inside p.inSlot v n
    | (.write,v,n) => inside (p.stack a) v n ∨ inside p.outSlot v n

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

end Quic.ShellFcntl
