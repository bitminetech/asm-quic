import Proofs.QuicOnLossTimerX86LossTake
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

def lossBumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 73, 3, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 2, []⟩]

theorem lossBumpScope (e : Loaded load a) :
    Scoped os.profile a.b (lossBumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 73) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 80) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossBump (e : Loaded load a) (scan : Scan a s 73 i best) :
    ∃ t, Runs a (lossBumpLog a.b) s t ∧ Scan a t (if (i+1).toNat < (3 : Address).toNat then 29 else 82) (i+1) best := by
  have c := scan.ready
  have h := scan.lead
  have p := c.here
  let u24 := op48ffc5 s
  have r23 := site23 e p
  have p24 : At a u24 76 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u25 := op4883fd03 u24
  have r24 := site24 e p24
  have p25 : At a u25 80 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.rip + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  have run := r23.append (r24)
  simp only [observe,p.pc,p24.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.b.eval u25.flags = decide ((i+1).toNat < (3 : Address).toNat) := by
    change Cc.b.eval (Flags.sub .q (s.regs.rbp+1) 3 u24.flags) = _
    rw [unsignedLT,h.index]
  have r := site25 e p25
  let dest := a.b.entry + BitVec.ofNat 64 (if (i+1).toNat < (3 : Address).toNat then 29 else 82)
  let z := {u25 with rip := dest}
  have jump : op72cb u25 = z := by
    unfold op72cb z dest
    rw [cond,p25.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 80#64 + 2 + (-53) = a.b.entry + BitVec.ofNat 64 29 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 29 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p25.pc] at r
  refine ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,?_,h.minimum,h.chosen⟩⟩
  change s.regs.rbp + 1 = _
  rw [h.index]

end Quic.OnLossTimer.X86_64
