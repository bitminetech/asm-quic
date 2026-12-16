import Proofs.QuicConfirmARM64Locate

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

variable {p : Buffers}

def localWord (p : Buffers) (i : Nat) := slot p (96+i)
def putLocal (p : Buffers) (m : Memory) (i : Nat) (v : Address) := m.write64 (localWord p i) v
def getLocal (p : Buffers) (m : Memory) (i : Nat) := m.read64 (localWord p i)

theorem local_arg (p : Buffers) (os : OS) : p.arg os.profile = localWord p 0 := by
  cases os <;> rfl

variable {m : Memory}

theorem Spills.put (h : Spills p s m) (g : Geometry os.profile p) (i : Nat)
    (fit : i+8 ≤ 16) (v : Address) : Spills p s (putLocal p m i v) := by
  have keep (j : Nat) (hj : j+8 ≤ 96) :
      (putLocal p m i v).read64 (slot p j) = m.read64 (slot p j) :=
    stack_keep g m j (96+i) (by omega) (by omega) (by omega) v
  exact ⟨(keep 0 (by decide)).trans h.saved29,
    (keep 8 (by decide)).trans h.saved30,
    (keep 16 (by decide)).trans h.saved19,
    (keep 24 (by decide)).trans h.saved20,
    (keep 32 (by decide)).trans h.saved21,
    (keep 40 (by decide)).trans h.saved22,
    (keep 48 (by decide)).trans h.saved23,
    (keep 56 (by decide)).trans h.saved24,
    (keep 64 (by decide)).trans h.saved25,
    (keep 72 (by decide)).trans h.saved26,
    (keep 80 (by decide)).trans h.saved27,
    (keep 88 (by decide)).trans h.saved28⟩

theorem local_written (g : Geometry os.profile p) (m : Memory) (i : Nat)
    (fit : i+8 ≤ 16) (v : Address) :
    getLocal p (putLocal p m i v) i = v :=
  stack_written g m (96+i) (by omega) v

theorem local_keep (g : Geometry os.profile p) (m : Memory) (i j : Nat)
    (wr : i+8 ≤ 16) (rd : j+8 ≤ 16) (apart : i+8 ≤ j ∨ j+8 ≤ i) (v : Address) :
    getLocal p (putLocal p m i v) j = getLocal p m j :=
  stack_keep g m (96+j) (96+i) (by omega) (by omega) (by omega) v

theorem local_frame (g : Geometry os.profile p) (m : Memory) (i : Nat)
    (fit : i+8 ≤ 16) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (putLocal p m i v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) g.stackValid) (stack_room g (96+i) 8 (by omega) (by decide)) hi

theorem Control.localStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 16) (v : Address)
    (mem : t.mem = putLocal (buffers a) s.mem i v)
    (live : t.status = .Running) (sp : t.sp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getLocal (buffers a) t.mem i = v := by
  have stack := local_frame e.geometry s.mem i fit v
  have saves := h.saved.put e.geometry i fit v
  have read := local_written e.geometry s.mem i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨live,sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)) prior

end Quic.Confirm.Machine.ARM64
