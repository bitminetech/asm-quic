import Proofs.QuicDetectLossNested
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86ScanTest
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def workWord (p : Buffers) (i : Nat) := slot p (32+i)
def putWork (p : Buffers) (m : Mem) (i : Nat) (v : Address) := m.writeSize .q (workWord p i) v
def getWork (p : Buffers) (m : Mem) (i : Nat) := m.readSize .q (workWord p i)

theorem work_base (p : Buffers) (os : OS) : p.work os.profile = workWord p 0 := by
  cases os <;> rfl

theorem work_written (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) : getWork p (putWork p m i v) i = v :=
  scratch_written g m (32+i) (by omega) v

theorem work_frame (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (putWork p m i v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in g.write_valid (stack_room g (32+i) 8 (by omega) (by decide)) hi

theorem Control.workStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 32) (v : Address)
    (mem : t.mem = putWork (buffers a) s.mem i v)
    (live : t.ms = none) (sp : t.regs.rsp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getWork (buffers a) t.mem i = v := by
  have stack := work_frame e.geometry s.mem i fit v
  have saves : Spills (buffers a) a.initial (putWork (buffers a) s.mem i v) := h.saved.stackPut e.geometry (32+i) (by omega) v
  have read := work_written e.geometry s.mem i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨live,sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)) prior

theorem work_output (p : Buffers) (os : OS) : p.work os.profile + 8 = workWord p 8 := by
  rw [work_base]
  unfold workWord slot
  rw [BitVec.add_assoc];rfl

theorem work_keep (g : Geometry os.profile p) (m : Mem) (i j : Nat)
    (wr : i+8 ≤ 32) (rd : j+8 ≤ 120) (apart : 32 + i+8 ≤ j ∨ j+8 ≤ 32 + i) (v : Address) :
    (putWork p m i v).readSize .q (slot p j) = m.readSize .q (slot p j) :=
  stack_keep g m j (32 + i) (by omega) (by omega) (by omega) v

structure RecordStart (a : Invocation os) (s : Cpu) (i : Nat) : Prop extends Launched a .record s where
  bound : i < a.input.x.occupied.length
  progress : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) i (arena a s)
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  number : s.mem.readSize .q (slot (buffers a) 16) = largest a
  delay : s.regs.r13 = delayW a.input.x
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = (latestLossW a.input.x i)
  cursor : s.mem.readSize .q (slot (buffers a) 8) = (BitVec.ofNat 64 i)
  first : s.mem.readSize .q (slot (buffers a) 80) = (earliestW (prefixCursor a.input.x i).2)
  last : s.mem.readSize .q (slot (buffers a) 88) = (lastW (prefixCursor a.input.x i).2)
  span : s.mem.readSize .q (slot (buffers a) 96) = (bestW (prefixCursor a.input.x i).2)
  history : s.mem.readSize .q (slot (buffers a) 64) = rowPtr (buffers a) a.input.ring a.input.x (prefixCursor a.input.x i).1
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 (prefixCursor a.input.x i).1.length
  conn : s.regs.rdi = connection a
  arg : s.regs.rsi = workWord (buffers a) 0
  out : s.regs.rdx = workWord (buffers a) 8
  word : getWork (buffers a) s.mem 0 = BitVec.ofNat 64 i

end Quic.DetectLoss.Machine.X86_64
