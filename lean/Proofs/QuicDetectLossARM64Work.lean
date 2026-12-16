import Proofs.QuicDetectLossNested
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ScanTest
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def workWord (p : Buffers) (i : Nat) := slot p (96+i)
def putWork (p : Buffers) (m : Memory) (i : Nat) (v : Address) := m.write64 (workWord p i) v
def getWork (p : Buffers) (m : Memory) (i : Nat) := m.read64 (workWord p i)

theorem work_base (p : Buffers) (os : OS) : p.work os.profile = workWord p 0 := by
  cases os <;> rfl

variable {m : Memory}

theorem Spills.workPut (h : Spills p s m) (g : Geometry os.profile p) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) : Spills p s (putWork p m i v) := by
  have keep (j : Nat) (hj : j+8 ≤ 96) :
      (putWork p m i v).read64 (slot p j) = m.read64 (slot p j) :=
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

theorem work_written (g : Geometry os.profile p) (m : Memory) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    getWork p (putWork p m i v) i = v :=
  stack_written g m (96+i) (by omega) v

theorem work_frame (g : Geometry os.profile p) (m : Memory) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (putWork p m i v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in g.write_valid (stack_room g (96+i) 8 (by omega) (by decide)) hi

theorem Control.workStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 32) (v : Address)
    (mem : t.mem = putWork (buffers a) s.mem i v)
    (live : t.status = .Running) (sp : t.sp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getWork (buffers a) t.mem i = v := by
  have stack := work_frame e.geometry s.mem i fit v
  have saves := h.saved.workPut e.geometry i fit v
  have read := work_written e.geometry s.mem i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨live,sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)) prior

theorem work_output (p : Buffers) (os : OS) : p.work os.profile + 8 = workWord p 8 := by
  rw [work_base]
  unfold workWord slot
  rw [BitVec.add_assoc];rfl

theorem work_keep (g : Geometry os.profile p) (m : Memory) (i j : Nat)
    (wr : i+8 ≤ 32) (rd : j+8 ≤ 176) (apart : 96 + i+8 ≤ j ∨ j+8 ≤ 96 + i) (v : Address) :
    (putWork p m i v).read64 (slot p j) = m.read64 (slot p j) :=
  stack_keep g m j (96 + i) (by omega) (by omega) (by omega) v

structure RecordStart (a : Invocation os) (s : State) (i : Nat) : Prop extends Launched a .record s where
  bound : i < a.input.x.occupied.length
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  number : reg s 25 = largest a
  delay : reg s 22 = delayW a.input.x
  cutoff : reg s 23 = cutoffW a.input.x
  latest : reg s 26 = (latestLossW a.input.x i)
  cursor : reg s 24 = (BitVec.ofNat 64 i)
  first : getLocal (buffers a) s.mem 32 = (earliestW (prefixCursor a.input.x i).2)
  last : getLocal (buffers a) s.mem 40 = (lastW (prefixCursor a.input.x i).2)
  span : getLocal (buffers a) s.mem 48 = (bestW (prefixCursor a.input.x i).2)
  history : getLocal (buffers a) s.mem 16 = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : getLocal (buffers a) s.mem 24 = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length
  conn : reg s 0 = connection a
  arg : reg s 1 = workWord (buffers a) 0
  out : reg s 2 = workWord (buffers a) 8
  word : getWork (buffers a) s.mem 0 = BitVec.ofNat 64 i

end Quic.DetectLoss.Machine.ARM64
