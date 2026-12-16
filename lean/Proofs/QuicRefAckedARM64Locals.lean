import Proofs.QuicRefAckedARM64Evidence
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




def localWord (p : Buffers) (i : Nat) := slot p (64+i)
def putLocal (p : Buffers) (m : Memory) (i : Nat) (v : Address) := m.write64 (localWord p i) v
def getLocal (p : Buffers) (m : Memory) (i : Nat) := m.read64 (localWord p i)

theorem local_arg (p : Buffers) (os : OS) : p.arg os.profile = localWord p 0 := by
  cases os <;> rfl

variable {m : Memory}

theorem Spills.put (h : Spills p s m) (g : Geometry os.profile p) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) : Spills p s (putLocal p m i v) := by
  have keep (j : Nat) (hj : j+8 ≤ 64) :
      (putLocal p m i v).read64 (slot p j) = m.read64 (slot p j) :=
    stack_keep g m j (64+i) (by omega) (by omega) (by omega) v
  exact ⟨(keep 0 (by decide)).trans h.saved29,
    (keep 8 (by decide)).trans h.saved30,
    (keep 16 (by decide)).trans h.saved19,
    (keep 24 (by decide)).trans h.saved20,
    (keep 32 (by decide)).trans h.saved21,
    (keep 40 (by decide)).trans h.saved22,
    (keep 48 (by decide)).trans h.saved23,
    (keep 56 (by decide)).trans h.saved24⟩

theorem local_written (g : Geometry os.profile p) (m : Memory) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    getLocal p (putLocal p m i v) i = v :=
  stack_written g m (64+i) (by omega) v

theorem local_keep (g : Geometry os.profile p) (m : Memory) (i j : Nat)
    (wr : i+8 ≤ 32) (rd : j+8 ≤ 32) (apart : i+8 ≤ j ∨ j+8 ≤ i) (v : Address) :
    getLocal p (putLocal p m i v) j = getLocal p m j :=
  stack_keep g m (64+j) (64+i) (by omega) (by omega) (by omega) v

theorem local_frame (g : Geometry os.profile p) (m : Memory) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (putLocal p m i v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in g.write_valid (stack_room g (64+i) 8 (by omega) (by decide)) hi

theorem FindEvidence.localWrite (ev : FindEvidence a s t) :
    t.mem = putLocal (buffers a) s.mem 0 (answer a) := by
  have mem := ev.mem
  rw [local_arg] at mem
  exact mem

end Quic.RefAcked.ARM64
