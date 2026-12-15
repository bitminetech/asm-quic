import Proofs.QuicHeapAllocRoute
import Proofs.QuicPut24Contract

namespace Quic.HeapAlloc.Registered
open Quic.Baseline Quic.Put24.Contract

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def xTrace (p : Buffers) : Segment → List Event
  | .guard =>
      [⟨p.entry + 0,7,some (.read,p.state + BitVec.ofNat 64 (952),8)⟩,
      ⟨p.entry + 7,3,some (.read,p.requested,8)⟩,
      ⟨p.entry + 10,4,none⟩,
      ⟨p.entry + 14,3,none⟩,
      ⟨p.entry + 17,6,none⟩]
  | .initialize =>
      [⟨p.entry + 0,7,some (.read,p.state + BitVec.ofNat 64 (952),8)⟩,
      ⟨p.entry + 7,3,some (.read,p.requested,8)⟩,
      ⟨p.entry + 10,4,none⟩,
      ⟨p.entry + 14,3,none⟩,
      ⟨p.entry + 17,6,none⟩,
      ⟨p.entry + 23,4,none⟩,
      ⟨p.entry + 27,5,none⟩,
      ⟨p.entry + 32,6,none⟩]
  | .grow =>
      [⟨p.entry + 38,3,none⟩,
      ⟨p.entry + 41,2,none⟩,
      ⟨p.entry + 43,3,none⟩,
      ⟨p.entry + 46,3,none⟩,
      ⟨p.entry + 49,2,none⟩]
  | .seek =>
      [⟨p.entry + 38,3,none⟩,
      ⟨p.entry + 41,2,none⟩,
      ⟨p.entry + 51,3,none⟩]
  | .skip k =>
      [⟨p.entry + 54,8,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 62,4,none⟩,
      ⟨p.entry + 66,2,none⟩,
      ⟨p.entry + 68,3,none⟩,
      ⟨p.entry + 71,6,none⟩,
      ⟨p.entry + 77,3,none⟩,
      ⟨p.entry + 80,3,none⟩,
      ⟨p.entry + 83,2,none⟩]
  | .exhausted k =>
      [⟨p.entry + 54,8,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 62,4,none⟩,
      ⟨p.entry + 66,2,none⟩,
      ⟨p.entry + 68,3,none⟩,
      ⟨p.entry + 71,6,none⟩]
  | .unlink start k offset next =>
      [⟨p.entry + 54,8,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 62,4,none⟩,
      ⟨p.entry + 66,2,none⟩,
      ⟨p.entry + 85,7,some (.read,p.state + BitVec.ofNat 64 (944),8)⟩,
      ⟨p.entry + 92,3,none⟩,
      ⟨p.entry + 95,4,none⟩,
      ⟨p.entry + 99,4,some (.read,p.state + BitVec.ofNat 64 (start+offset+8),8)⟩,
      ⟨p.entry + 103,8,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 111,4,none⟩,
      ⟨p.entry + 115,2,none⟩] ++
      (if next = noBlock then [] else [⟨p.entry + 117,9,some (.write,p.state + BitVec.ofNat 64 (start+next+16),8)⟩])
  | .divide start offset k =>
      [⟨p.entry + 126,3,none⟩,
      ⟨p.entry + 129,2,none⟩,
      ⟨p.entry + 131,3,none⟩,
      ⟨p.entry + 134,3,none⟩,
      ⟨p.entry + 137,4,none⟩,
      ⟨p.entry + 141,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)),4)⟩,
      ⟨p.entry + 145,9,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4),4)⟩,
      ⟨p.entry + 154,9,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8),8)⟩,
      ⟨p.entry + 163,9,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16),8)⟩,
      ⟨p.entry + 172,8,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 180,2,none⟩]
  | .allocate block =>
      [⟨p.entry + 126,3,none⟩,
      ⟨p.entry + 129,2,none⟩,
      ⟨p.entry + 182,3,some (.write,p.state + BitVec.ofNat 64 (block),4)⟩,
      ⟨p.entry + 185,7,some (.write,p.state + BitVec.ofNat 64 (block+4),4)⟩,
      ⟨p.entry + 192,7,some (.read,p.state + BitVec.ofNat 64 (960),8)⟩,
      ⟨p.entry + 199,3,none⟩,
      ⟨p.entry + 202,7,some (.write,p.state + BitVec.ofNat 64 (960),8)⟩,
      ⟨p.entry + 209,3,none⟩,
      ⟨p.entry + 212,4,none⟩,
      ⟨p.entry + 216,2,none⟩]
  | .clear =>
      [⟨p.entry + 218,2,none⟩]
  | .finish =>
      [⟨p.entry + 220,3,some (.write,p.payload,8)⟩,
      ⟨p.entry + 223,2,none⟩,
      ⟨p.entry + 225,1,some (.read,p.stack,8)⟩]

def rvTrace (p : Buffers) : Segment → List Event
  | .guard =>
      [⟨p.entry + 0,4,some (.read,p.state + BitVec.ofNat 64 (952),8)⟩,
      ⟨p.entry + 4,4,some (.read,p.requested,8)⟩,
      ⟨p.entry + 8,4,none⟩,
      ⟨p.entry + 12,4,none⟩]
  | .initialize =>
      [⟨p.entry + 0,4,some (.read,p.state + BitVec.ofNat 64 (952),8)⟩,
      ⟨p.entry + 4,4,some (.read,p.requested,8)⟩,
      ⟨p.entry + 8,4,none⟩,
      ⟨p.entry + 12,4,none⟩,
      ⟨p.entry + 16,4,none⟩,
      ⟨p.entry + 20,4,none⟩,
      ⟨p.entry + 24,4,none⟩]
  | .grow =>
      [⟨p.entry + 28,4,none⟩,
      ⟨p.entry + 32,4,none⟩,
      ⟨p.entry + 36,4,none⟩,
      ⟨p.entry + 40,4,none⟩]
  | .seek =>
      [⟨p.entry + 28,4,none⟩,
      ⟨p.entry + 44,4,none⟩,
      ⟨p.entry + 48,4,none⟩,
      ⟨p.entry + 52,4,none⟩]
  | .skip k =>
      [⟨p.entry + 56,4,none⟩,
      ⟨p.entry + 60,4,none⟩,
      ⟨p.entry + 64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 68,4,none⟩,
      ⟨p.entry + 72,4,none⟩,
      ⟨p.entry + 76,4,none⟩,
      ⟨p.entry + 80,4,none⟩,
      ⟨p.entry + 84,4,none⟩]
  | .exhausted k =>
      [⟨p.entry + 56,4,none⟩,
      ⟨p.entry + 60,4,none⟩,
      ⟨p.entry + 64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 68,4,none⟩,
      ⟨p.entry + 72,4,none⟩]
  | .unlink start k offset next =>
      [⟨p.entry + 56,4,none⟩,
      ⟨p.entry + 60,4,none⟩,
      ⟨p.entry + 64,4,some (.read,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 68,4,none⟩,
      ⟨p.entry + 88,4,some (.read,p.state + BitVec.ofNat 64 (944),8)⟩,
      ⟨p.entry + 92,4,none⟩,
      ⟨p.entry + 96,4,none⟩,
      ⟨p.entry + 100,4,some (.read,p.state + BitVec.ofNat 64 (start+offset+8),8)⟩,
      ⟨p.entry + 104,4,none⟩,
      ⟨p.entry + 108,4,none⟩,
      ⟨p.entry + 112,4,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 116,4,none⟩] ++
      (if next = noBlock then [] else [⟨p.entry + 120,4,none⟩,⟨p.entry + 124,4,some (.write,p.state + BitVec.ofNat 64 (start+next+16),8)⟩])
  | .divide start offset k =>
      [⟨p.entry + 128,4,none⟩,
      ⟨p.entry + 132,4,none⟩,
      ⟨p.entry + 136,4,none⟩,
      ⟨p.entry + 140,4,none⟩,
      ⟨p.entry + 144,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)),4)⟩,
      ⟨p.entry + 148,4,none⟩,
      ⟨p.entry + 152,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4),4)⟩,
      ⟨p.entry + 156,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8),8)⟩,
      ⟨p.entry + 160,4,some (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16),8)⟩,
      ⟨p.entry + 164,4,none⟩,
      ⟨p.entry + 168,4,none⟩,
      ⟨p.entry + 172,4,none⟩,
      ⟨p.entry + 176,4,some (.write,p.state + BitVec.ofNat 64 (headField k),8)⟩,
      ⟨p.entry + 180,4,none⟩]
  | .allocate block =>
      [⟨p.entry + 128,4,none⟩,
      ⟨p.entry + 184,4,some (.write,p.state + BitVec.ofNat 64 (block),4)⟩,
      ⟨p.entry + 188,4,some (.write,p.state + BitVec.ofNat 64 (block+4),4)⟩,
      ⟨p.entry + 192,4,some (.read,p.state + BitVec.ofNat 64 (960),8)⟩,
      ⟨p.entry + 196,4,none⟩,
      ⟨p.entry + 200,4,some (.write,p.state + BitVec.ofNat 64 (960),8)⟩,
      ⟨p.entry + 204,4,none⟩,
      ⟨p.entry + 208,4,none⟩,
      ⟨p.entry + 212,4,none⟩]
  | .clear =>
      [⟨p.entry + 216,4,none⟩]
  | .finish =>
      [⟨p.entry + 220,4,some (.write,p.payload,8)⟩,
      ⟨p.entry + 224,4,none⟩,
      ⟨p.entry + 228,4,none⟩]


def accesses (p : Buffers) (rv : Bool) : Segment → List (Access × Address × Nat)
  | .guard => [(.read,p.state + BitVec.ofNat 64 (952),8),
      (.read,p.requested,8)]
  | .initialize => [(.read,p.state + BitVec.ofNat 64 (952),8),
      (.read,p.requested,8)]
  | .grow => []
  | .seek => []
  | .skip k => [(.read,p.state + BitVec.ofNat 64 (headField k),8)]
  | .exhausted k => [(.read,p.state + BitVec.ofNat 64 (headField k),8)]
  | .unlink start k offset next => [(.read,p.state + BitVec.ofNat 64 (headField k),8),
      (.read,p.state + BitVec.ofNat 64 (944),8),
      (.read,p.state + BitVec.ofNat 64 (start+offset+8),8),
      (.write,p.state + BitVec.ofNat 64 (headField k),8)] ++
      (if next = noBlock then [] else [(.write,p.state + BitVec.ofNat 64 (start+next+16),8)])
  | .divide start offset k => [(.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)),4),
      (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+4),4),
      (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+8),8),
      (.write,p.state + BitVec.ofNat 64 (start+(offset+blockBytes k)+16),8),
      (.write,p.state + BitVec.ofNat 64 (headField k),8)]
  | .allocate block => [(.write,p.state + BitVec.ofNat 64 (block),4),
      (.write,p.state + BitVec.ofNat 64 (block+4),4),
      (.read,p.state + BitVec.ofNat 64 (960),8),
      (.write,p.state + BitVec.ofNat 64 (960),8)]
  | .clear => []
  | .finish => [(.write,p.payload,8)] ++
      (if rv then [] else [(.read,p.stack,8)])

def schedule (rv : Bool) := if rv then rvTrace else xTrace
def textBytes (rv : Bool) : Nat := if rv then 232 else 226
def stackBytes (rv : Bool) : Nat := if rv then 0 else 8

theorem schedule_data (p : Buffers) (rv : Bool) (z : Segment) :
    ((schedule rv p z).filterMap Event.data) = accesses p rv z := by
  cases rv <;> cases z <;> simp only [schedule,rvTrace,xTrace,accesses,if_true,Bool.false_eq_true,if_false]
  all_goals first | rfl | split <;> rfl

theorem schedule_length (p : Buffers) (rv : Bool) (z : Segment) :
    (schedule rv p z).length ≤ z.limit := by
  cases rv <;> cases z <;>
    simp only [schedule,rvTrace,xTrace,Segment.limit,if_true,Bool.false_eq_true,if_false,
      List.length_append,List.length_cons,List.length_nil] <;>
    first | decide | split <;> simp

def allowed (p : Buffers) (rv : Bool) : Access × Address × Nat → Prop
  | (.read,q,w) => inside p.stateRegion q w ∨ inside p.requestRegion q w ∨
      inside ⟨p.stack,stackBytes rv⟩ q w
  | (.write,q,w) => inside p.stateRegion q w ∨ inside p.payloadRegion q w

theorem Leg.access {rv : Bool} {p : Buffers} (l : Leases p (textBytes rv) (stackBytes rv))
    {a b m u z} (leg : Leg p a m z b u) :
    ∀ d ∈ accesses p rv z, allowed p rv d := by
  cases leg with
  | oversize h _ _ | beginSizing h _ =>
    have room := h.containsHeap
    unfold fixedBytes at room
    intro d hd
    simp only [accesses,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inl (stateFits l (by omega) (by decide))
    · exact Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
  | skip fit below bound _ | exhausted fit bound _ =>
    intro d hd
    simp only [accesses,List.mem_singleton] at hd
    subst d
    exact Or.inl (stateFits l (Nat.le_trans (head_fits (by omega)) fit) (by decide))
  | unlink h bound _ _ block _ successor =>
    have room := h.containsHeap
    have fit := (offset_free_bounds h block).2
    unfold fixedBytes at room
    intro d hd
    simp only [accesses,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with (rfl | rfl | rfl | rfl) | tail
    · exact Or.inl (stateFits l (Nat.le_trans (head_fits bound) (by unfold fixedBytes; omega)) (by decide))
    · exact Or.inl (stateFits l (by omega) (by decide))
    · exact Or.inl (stateFits l (by omega) (by decide))
    · exact Or.inl (stateFits l (Nat.le_trans (head_fits bound) (by unfold fixedBytes; omega)) (by decide))
    · split at tail
      · exact (List.not_mem_nil tail).elim
      · rename_i ne
        have succ := (offset_free_bounds h (successor ne)).2
        simp only [List.mem_singleton] at tail
        subst d
        exact Or.inl (stateFits l (by omega) (by decide))
  | divide bound _ _ fit header =>
    intro d hd
    simp only [accesses,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (stateFits l (by omega) (by decide))
      | exact Or.inl (stateFits l (Nat.le_trans (head_fits (by omega)) header) (by decide))
  | allocate _ header _ fit _ =>
    unfold fixedBytes at header
    intro d hd
    simp only [accesses,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      exact Or.inl (stateFits l (by omega) (by decide))
  | finish =>
    intro d hd
    cases rv <;> simp [accesses] at hd
    · rcases hd with rfl | rfl
      · exact Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩
      · exact Or.inr (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
    · subst d
      exact Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩
  | grow | seek | clear => simp [accesses]

end Quic.HeapAlloc.Registered
