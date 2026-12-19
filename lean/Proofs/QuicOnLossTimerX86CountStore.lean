import Proofs.QuicOnLossTimerX86CountCheck
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {r : SentRing}

def countStoreLog (p : Buffers) : List Event :=
  [⟨p.entry + 490, 7, [(.read, backoffAddr p,8),(.write, backoffAddr p,8)]⟩]

theorem countStoreScope (e : Loaded load a) :
    Scoped os.profile a.b (countStoreLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 490) (w := 7) (by rw [len];decide) (by decide) (readModifyWord e g.backoff)) ?_
  exact Scoped.empty

theorem countStore (e : Loaded load a) (inc : oldCount a.b (original a) ≠ unset)
    (c : Updated a s 490 (rewound a.b (original a) q r)) :
    ∃ t, Runs a (countStoreLog a.b) s t ∧ Updated a t 497 (probed a.b (original a) q r) := by
  rw [probed_succ inc]
  have g := e.geometry
  have area := g.backoff
  let value := oldCount a.b (original a) + 1
  have bank : Saved a (bytes s.mem) := c.bank
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (backoffAddr a.b) value
  have p := c.here
  let t := op48ff83f8080000 s
  have path := site122 e p
  have w := c.view.counter g
  have raw : s.mem.readSize .q (s.regs.rbx + 2296) = oldCount a.b (original a) := by
    rw [c.conn];exact (read_word _ _ w.fit).trans w.value
  have store : t.mem = s.mem.writeSize .q (backoffAddr a.b) value := by
    change s.mem.writeSize .q (s.regs.rbx + 2296) (s.mem.readSize .q (s.regs.rbx + 2296) + 1) = _
    rw [raw,c.conn];rfl
  simp only [observe,p.pc,c.conn,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path
  obtain ⟨fr,eq⟩ := store_at e p.frame (.inl area) store
  rw [←eq] at writtenBank writtenView
  have pc : At a t 497 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc];rfl
  exact ⟨t,path,⟨pc,c.sp,writtenBank,c.ambient⟩,writtenView,c.state,c.conn⟩

def countLog (a : Invocation os) :=
  if oldCount a.b (original a) = unset then countCheckLog a.b else countCheckLog a.b ++ countStoreLog a.b

theorem advanceCount (e : Loaded load a)
    (c : Updated a s 480 (rewound a.b (original a) q r)) :
    ∃ t, Runs a (countLog a) s t ∧ Scoped os.profile a.b (countLog a) ∧
      Updated a t 497 (probed a.b (original a) q r) := by
  obtain ⟨u,run,here⟩ := countCheck e c
  by_cases sat : oldCount a.b (original a) = unset
  · rw [if_pos sat] at here
    rw [countLog,if_pos sat,probed_same e.geometry sat]
    exact ⟨u,run,countCheckScope e,here⟩
  · rw [if_neg sat] at here
    obtain ⟨t,store,final⟩ := countStore e sat here
    rw [countLog,if_neg sat]
    exact ⟨t,run.append store,(countCheckScope e).append (countStoreScope e),final⟩

end Quic.OnLossTimer.X86_64
