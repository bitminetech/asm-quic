import Proofs.QuicOnLossTimerX86UnackedWalk
import Proofs.QuicOnLossTimerCounter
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

def countCheckLog (p : Buffers) : List Event :=
  [⟨p.entry + 480, 8, [(.read, backoffAddr p,8)]⟩,
   ⟨p.entry + 488, 2, []⟩]

theorem countCheckScope (e : Loaded load a) :
    Scoped os.profile a.b (countCheckLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 480) (w := 8) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, backoffAddr a.b,8) from .inr (.inl g.backoff)))) ?_
  refine Scoped.cons (g.observed (d := 488) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem countCheckAt {v : Address} {m : Bytes} (e : Loaded load a)
    (c : Updated a s 480 m) (w : Word os.profile a.b (bytes s.mem) (backoffAddr a.b) v) :
    ∃ t, Runs a (countCheckLog a.b) s t ∧
      Updated a t (if v = unset then 497 else 490) m := by
  have g := e.geometry
  have p := c.here
  let u121 := op4883bbf8080000ff s
  have r120 := site120 e p
  have p121 : At a u121 488 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 8 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r120
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have raw : s.mem.readSize .q (s.regs.rbx + 2296) = v := by
    rw [c.conn];exact (read_word _ _ w.fit).trans w.value
  have cond : Cc.e.eval u121.flags = decide (v = unset) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx + 2296)) (Value.trunc .q (-1)) s.flags) = _
    rw [equalWords,raw,show Value.trunc .q (-1) = unset by decide +kernel]
  have r := site121 e p121
  let dest := a.b.entry + BitVec.ofNat 64 (if v = unset then 497 else 490)
  let z := {u121 with rip := dest}
  have jump : op7407 u121 = z := by
    unfold op7407 z dest
    rw [cond,p121.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 488#64 + 2 + 7 = a.b.entry + BitVec.ofNat 64 497 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 497 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p121.pc] at r
  have path := run.append r
  simp only [observe,c.conn,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,List.cons_append,List.nil_append] at path
  refine ⟨z,path,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩⟩

theorem countCheck (e : Loaded load a)
    (c : Updated a s 480 (rewound a.b (original a) q r)) :
    ∃ t, Runs a (countCheckLog a.b) s t ∧
      Updated a t (if oldCount a.b (original a) = unset then 497 else 490)
        (rewound a.b (original a) q r) :=
  countCheckAt e c (c.view.counter e.geometry)

end Quic.OnLossTimer.X86_64
