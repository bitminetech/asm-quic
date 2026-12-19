import Proofs.QuicOnLossTimerX86ProbeTake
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
variable {f : Space → Address} {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def probeBumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 309, 3, []⟩,
   ⟨p.entry + 312, 4, []⟩,
   ⟨p.entry + 316, 6, []⟩]

theorem probeBumpScope (e : Loaded load a) :
    Scoped os.profile a.b (probeBumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 309) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeBump (e : Loaded load a) (scan : ProbeScan a f s 309 i best) :
    ∃ t, Runs a (probeBumpLog a.b) s t ∧ ProbeScan a f t (if (i+1).toNat < (3 : Address).toNat then 168 else 322) (i+1) best := by
  have c := scan.ready
  have h := scan.lead
  have p := c.here
  let u81 := op48ffc5 s
  have r80 := site80 e p
  have p81 : At a u81 312 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u82 := op4883fd03 u81
  have r81 := site81 e p81
  have p82 : At a u82 316 := by
    refine ⟨?_,p81.live,p81.frame⟩
    change u81.rip + 4 = _
    rw [p81.pc,BitVec.add_assoc]
    rfl
  have run := r80.append (r81)
  simp only [observe,p.pc,p81.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.b.eval u82.flags = decide ((i+1).toNat < (3 : Address).toNat) := by
    change Cc.b.eval (Flags.sub .q (s.regs.rbp+1) 3 u81.flags) = _
    rw [unsignedLT,h.index]
  have r := site82 e p82
  let dest := a.b.entry + BitVec.ofNat 64 (if (i+1).toNat < (3 : Address).toNat then 168 else 322)
  let z := {u82 with rip := dest}
  have jump : op0f8266ffffff u82 = z := by
    unfold op0f8266ffffff z dest
    rw [cond,p82.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 316#64 + 6 + (-154) = a.b.entry + BitVec.ofNat 64 168 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 168 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p82.pc] at r
  refine ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,?_,h.minimum,h.chosen⟩⟩
  change s.regs.rbp + 1 = _
  rw [h.index]

end Quic.OnLossTimer.X86_64
