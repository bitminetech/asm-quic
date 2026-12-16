import Proofs.QuicHandshakeCompleteX86Locate

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

variable {p : Buffers}

def localWord (p : Buffers) (i : Nat) := slot p (i)
def putLocal (p : Buffers) (m : Mem) (i : Nat) (v : Address) := m.writeSize .q (localWord p i) v
def getLocal (p : Buffers) (m : Mem) (i : Nat) := m.readSize .q (localWord p i)

theorem local_arg (p : Buffers) (os : OS) : p.arg os.profile = localWord p 0 := by
  cases os <;> rfl

variable {m : Mem}

theorem Spills.put (h : Spills p s m) (g : Geometry os.profile p) (i : Nat)
    (fit : i+8 ≤ 16) (v : Address) : Spills p s (putLocal p m i v) := by
  have keep (j : Nat) (hj : 40 ≤ j ∧ j+8 ≤ 64) :
      (putLocal p m i v).readSize .q (slot p j) = m.readSize .q (slot p j) :=
    stack_keep g m j (i) (by omega) (by omega) (by omega) v
  exact ⟨(keep 48 (by decide)).trans h.savedrbx,
    (keep 40 (by decide)).trans h.savedrbp,
    (keep 56 (by decide)).trans h.link⟩

theorem local_written (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 16) (v : Address) :
    getLocal p (putLocal p m i v) i = v :=
  stack_written g m (i) (by omega) v

theorem local_keep (g : Geometry os.profile p) (m : Mem) (i j : Nat)
    (wr : i+8 ≤ 16) (rd : j+8 ≤ 16) (apart : i+8 ≤ j ∨ j+8 ≤ i) (v : Address) :
    getLocal p (putLocal p m i v) j = getLocal p m j :=
  stack_keep g m (j) (i) (by omega) (by omega) (by omega) v

theorem local_frame (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 16) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (putLocal p m i v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) g.stackValid) (stack_room g (i) 8 (by omega) (by decide)) hi

theorem Control.localStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 16) (v : Address)
    (mem : t.mem = putLocal (buffers a) s.mem i v)
    (live : t.ms = none) (sp : t.regs.rsp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getLocal (buffers a) t.mem i = v := by
  have stack := local_frame e.geometry s.mem i fit v
  have saves := h.saved.put e.geometry i fit v
  have read := local_written e.geometry s.mem i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨live,sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)) prior

end Quic.HandshakeComplete.Machine.X86_64
