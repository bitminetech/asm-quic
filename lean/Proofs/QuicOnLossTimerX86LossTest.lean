import Proofs.QuicOnLossTimerX86Compare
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

def lossTestLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 58, 4, [(.read, spaceBase p.connection q + 56,8)]⟩,
   ⟨p.entry + 62, 3, []⟩,
   ⟨p.entry + 65, 2, []⟩]

theorem lossTestScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (lossTestLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 58) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection q + 56,8) from (h.loss g q).scope))) ?_
  refine Scoped.cons (g.observed (d := 62) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 65) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossTest {u : Cpu} (e : Loaded load a)
    (hit : Found a q.id 58 u s) (h : Leader a s q.id best) :
    ∃ z, Runs a (lossTestLog a.b q) s z ∧
      Scan a z (if (low (times a) best).toNat ≤ (times a q).toNat then 73 else 67) q.id best ∧
      z.regs.rcx = times a q := by
  have c := hit.ready
  have w := c.view.loss e.geometry q
  have p := c.here
  have value : s.mem.readSize .q (s.regs.rax+56) = times a q := by
    rw [hit.base,read_word _ _ w.fit];exact w.value
  let u19 := op488b4838 s
  have r18 := site18 e p
  have p19 : At a u19 62 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u20 := op4c39e1 u19
  have r19 := site19 e p19
  have p20 : At a u20 65 := by
    refine ⟨?_,p19.live,p19.frame⟩
    change u19.rip + 3 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have run := r18.append (r19)
  simp only [observe,p.pc,p19.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.ae.eval u20.flags = decide ((low (times a) best).toNat ≤ (times a q).toNat) := by
    change Cc.ae.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rax+56)) s.regs.r12 s.flags) = _
    rw [unsignedGE,value,h.minimum]
  have r := site20 e p20
  let dest := a.b.entry + BitVec.ofNat 64 (if (low (times a) best).toNat ≤ (times a q).toNat then 73 else 67)
  let z := {u20 with rip := dest}
  have jump : op7306 u20 = z := by
    unfold op7306 z dest
    rw [cond,p20.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 65#64 + 2 + 6 = a.b.entry + BitVec.ofNat 64 73 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 73 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p20.pc] at r
  refine ⟨z,?_,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.index,h.minimum,h.chosen⟩,value⟩
  have path := run.append r
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,hit.base,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path
  exact path

end Quic.OnLossTimer.X86_64
