import Proofs.QuicOnLossTimerARM64CountCheck
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {r : SentRing}

def countStoreLog (p : Buffers) : List Event :=
  [⟨p.entry + 480, 4, [(.write, backoffAddr p,8)]⟩]

theorem countStoreScope (e : Loaded load a) :
    Scoped os.profile a.b (countStoreLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, backoffAddr a.b,8) from .inl g.backoff))) ?_
  exact Scoped.empty

theorem countStore (e : Loaded load a) (inc : oldCount a.b (original a) ≠ unset)
    (c : Updated a s 480 (rewound a.b (original a) q r)) (src : reg s 9 = oldCount a.b (original a) + 1) :
    ∃ t, Runs a (countStoreLog a.b) s t ∧ Updated a t 484 (probed a.b (original a) q r) := by
  rw [probed_succ inc]
  have g := e.geometry
  have area := g.backoff
  let value := oldCount a.b (original a) + 1
  have bank : Saved a (bytes s.mem) := c.bank
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (backoffAddr a.b) value
  have p := c.here
  let t := opf9047e69 s
  have path := site120 e p
    (by rw [c.conn];exact p.frame.write e _ _ (.inl area))
  have store : t.mem = s.mem.write64 (backoffAddr a.b) value := by
    change s.mem.write64 (reg s 19 + 2296) (reg s 9) = _
    rw [c.conn,src];rfl
  simp only [observe,c.conn] at path
  obtain ⟨fr,eq⟩ := store_at e p.frame (.inl area) store
  rw [←eq] at writtenBank writtenView
  have pc : At a t 484 := by
    refine ⟨?_,p.live,fr⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  exact ⟨t,path,⟨pc,c.sp,writtenBank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,writtenView,c.state,c.conn⟩

def countLog (a : Invocation os) :=
  if oldCount a.b (original a) = unset then countCheckLog a.b else countCheckLog a.b ++ countStoreLog a.b

theorem advanceCount (e : Loaded load a)
    (c : Updated a s 468 (rewound a.b (original a) q r)) :
    ∃ t, Runs a (countLog a) s t ∧ Scoped os.profile a.b (countLog a) ∧
      Updated a t 484 (probed a.b (original a) q r) := by
  obtain ⟨u,run,here,src⟩ := countCheck e c
  by_cases sat : oldCount a.b (original a) = unset
  · rw [if_pos sat] at here
    rw [countLog,if_pos sat,probed_same e.geometry sat]
    exact ⟨u,run,countCheckScope e,here⟩
  · rw [if_neg sat] at here
    obtain ⟨t,store,final⟩ := countStore e sat here src
    rw [countLog,if_neg sat]
    exact ⟨t,run.append store,(countCheckScope e).append (countStoreScope e),final⟩

end Quic.OnLossTimer.ARM64
