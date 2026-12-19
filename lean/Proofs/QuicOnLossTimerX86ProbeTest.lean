import Proofs.QuicOnLossTimerX86ProbeInit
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

def probeTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 298, 3, []⟩,
   ⟨p.entry + 301, 2, []⟩]

theorem probeTestScope (e : Loaded load a) :
    Scoped os.profile a.b (probeTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 298) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 301) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeTest (e : Loaded load a)
    (c : Ready a s 298) (h : ProbeLeader f s q.id best)
    (val : s.regs.rax = f q) :
    ∃ z, Runs a (probeTestLog a.b) s z ∧
      ProbeScan a f z (if (low f best).toNat ≤ (f q).toNat then 309 else 303) q.id best ∧
      z.regs.rax = f q := by
  have p := c.here
  let u77 := op4c39e0 s
  have r76 := site76 e p
  have p77 : At a u77 301 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r76
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.ae.eval u77.flags = decide ((low f best).toNat ≤ (f q).toNat) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax s.regs.r12 s.flags) = _
    rw [unsignedGE,val,h.minimum]
  have r := site77 e p77
  let dest := a.b.entry + BitVec.ofNat 64 (if (low f best).toNat ≤ (f q).toNat then 309 else 303)
  let z := {u77 with rip := dest}
  have jump : op7306 u77 = z := by
    unfold op7306 z dest
    rw [cond,p77.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 301#64 + 2 + 6 = a.b.entry + BitVec.ofNat 64 309 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 309 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p77.pc] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.index,h.minimum,h.chosen⟩,val⟩

end Quic.OnLossTimer.X86_64
