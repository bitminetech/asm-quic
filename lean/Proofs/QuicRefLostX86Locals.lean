import Proofs.QuicRefLostX86Evidence
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


def localWord (p : Buffers) (i : Nat) := slot p (0+i)
def putLocal (p : Buffers) (m : Mem) (i : Nat) (v : Address) := m.writeSize .q (localWord p i) v
def getLocal (p : Buffers) (m : Mem) (i : Nat) := m.readSize .q (localWord p i)

theorem local_arg (p : Buffers) (os : OS) : p.arg os.profile = localWord p 0 := by
  cases os <;> rfl

variable {m : Mem}

theorem Spills.put (h : Spills p s m) (g : Geometry os.profile p) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) : Spills p s (putLocal p m i v) := by
  have keep (j : Nat) (hj : 40 ≤ j ∧ j+8 ≤ 80) :
      (putLocal p m i v).readSize .q (slot p j) = m.readSize .q (slot p j) :=
    stack_keep g m j (0+i) (by omega) (by omega) (by omega) v
  exact ⟨(keep 64 (by decide)).trans h.savedrbx,
    (keep 56 (by decide)).trans h.savedrbp,
    (keep 48 (by decide)).trans h.savedr12,
    (keep 40 (by decide)).trans h.savedr13,
    (keep 72 (by decide)).trans h.link⟩

theorem local_written (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    getLocal p (putLocal p m i v) i = v :=
  stack_written g m (0+i) (by omega) v

theorem local_keep (g : Geometry os.profile p) (m : Mem) (i j : Nat)
    (wr : i+8 ≤ 32) (rd : j+8 ≤ 32) (apart : i+8 ≤ j ∨ j+8 ≤ i) (v : Address) :
    getLocal p (putLocal p m i v) j = getLocal p m j :=
  stack_keep g m (0+j) (0+i) (by omega) (by omega) (by omega) v

theorem local_frame (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (putLocal p m i v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in g.write_valid (stack_room g (0+i) 8 (by omega) (by decide)) hi

theorem FindEvidence.localWrite (ev : FindEvidence a s t) :
    t.mem = putLocal (buffers a) s.mem 0 (answer a) := by
  have mem := ev.mem
  rw [local_arg] at mem
  exact mem

end Quic.RefLost.X86_64
