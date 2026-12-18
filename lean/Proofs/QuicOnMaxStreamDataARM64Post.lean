import Proofs.QuicOnMaxStreamDataARM64Test


namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def raiseLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 68, 4, [(.write,loc,8)]⟩]

structure Updated (a : Invocation os) (s : State) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + 72
  status : reg s 0 = 0
  arena : PeerStream.Registered.Agree a.b.extent (view (bytes s.mem) a.b.state) (expected a.input).arena
  code : wordAt (bytes s.mem) a.b.output = BitVec.ofNat 64 (expected a.input).error
  offset : wordAt (bytes s.mem) (a.b.output+8) = BitVec.ofNat 64 (expected a.input).offset

theorem bypass (h : Resolved a s) (r : Tested a s 72) (z : (resolved a.input).offset = 0) :
    Updated a s := by
  have eq : expected a.input = result a := by
    change increase (resolved a.input) a.input.maximum = resolved a.input
    rw [increase,if_pos z]
  refine ⟨r.base,r.pc,r.status,?_,?_,?_⟩ <;> rw [eq]
  · exact h.arena
  · exact h.code
  · exact h.offset

theorem stored (e : Loaded load a) (h : Resolved a s)
    (nz : (resolved a.input).offset ≠ 0)
    (spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem))
    (store : bytes t.mem = written (bytes s.mem) (location a.input) (chosen a.input)) :
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    PeerStream.Registered.Agree a.b.extent (view (bytes t.mem) a.b.state) (expected a.input).arena ∧
    wordAt (bytes t.mem) a.b.output = BitVec.ofNat 64 (expected a.input).error ∧
    wordAt (bytes t.mem) (a.b.output+8) = BitVec.ofNat 64 (expected a.input).offset := by
  have g := e.geometry
  have f := field a.input g nz
  have same := unchanged (resolved a.input) a.input.maximum
  rw [store]
  refine ⟨?_,after a.input f nz h.arena,?_,?_⟩
  · intro j hj
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans (spill j hj)
  · exact (arena_preserves f.scope (g.stateApart List.mem_cons_self) g.answerWords.1 _ _).trans
      (h.code.trans (congrArg (BitVec.ofNat 64) same.1.symm))
  · exact (arena_preserves f.scope (g.stateApart List.mem_cons_self) g.answerWords.2.1 _ _).trans
      (h.offset.trans (congrArg (BitVec.ofNat 64) same.2.symm))

end Quic.OnMaxStreamData.ARM64
