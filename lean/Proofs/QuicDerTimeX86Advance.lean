import Proofs.QuicDerTimeX86Iteration

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def advanceLog (b : Buffers) : List Event :=
  [⟨b.entry + 144, 3, []⟩,
   ⟨b.entry + 147, 5, []⟩,
   ⟨b.entry + 152, 4, []⟩,
   ⟨b.entry + 156, 5, []⟩,
   ⟨b.entry + 161, 3, []⟩,
   ⟨b.entry + 164, 2, []⟩]

theorem stageBase (os : OS) (b : Buffers) : b.stage os.profile = frameBase b := by
  cases os <;> simp [Buffers.stage,Buffers.fp,Registered.frame,frameBase,Quic.DerDigits.X86_64.OS.profile]

theorem canonicalSite (e : Loaded load a) (off : Nat) (lt : off < 556) :
    canonical (a.b.entry + BitVec.ofNat 64 off) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,
    e.geometry.site (by rw [size];exact lt)⟩).2

theorem advance {n i : Nat} (e : Loaded load a) (hi : i < 6)
    (prior : Cursor a s n i) (r : Resumed a s t n i) :
    ∃ u, Runs a (advanceLog a.b) t u ∧
      Iteration a u n (i+1) (if i+1 < 6 then 101 else 166) := by
  have c := prior.resume r
  have p38 : At a t 144 := by
    refine ⟨?_,r.live,r.frame⟩
    rw [r.pc]
    cases os <;> rfl
  let u39 := op4801eb t
  have r38 := site38 e p38
  have p39 : At a u39 147 := by
    refine ⟨?_,p38.live,p38.frame⟩
    change t.rip + 3 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  let u40 := opbd02000000 u39
  have r39 := site39 e p39
  have p40 : At a u40 152 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change u39.rip + 5 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op4983c408 u40
  have r40 := site40 e p40
  have p41 : At a u41 156 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.rip + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  let u42 := op488d442440 u41
  have r41 := site41 e p41
  have p42 : At a u42 161 := by
    refine ⟨?_,p41.live,p41.frame⟩
    change u41.rip + 5 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := op4939c4 u42
  have r42 := site42 e p42
  have p43 : At a u43 164 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change u42.rip + 3 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have r43 := site43 e p43
  let dest := a.b.entry + BitVec.ofNat 64 (if i+1 < 6 then 101 else 166)
  let v := {u43 with rip := dest}
  have cond : Cc.ne.eval u43.flags = decide (i+1 < 6) := by
    change Cc.ne.eval (Flags.sub .q (t.regs.r12+8) (t.regs.rsp+64) u42.flags) = _
    rw [different,c.ptr,field_step,r.stack,←stageBase os,field_test _ _ _ hi]
  have jump : op75bf u43 = v := by
    unfold op75bf v dest
    rw [cond,p43.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 164#64 + 2 + (-65) = a.b.entry + BitVec.ofNat 64 101 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 101 (by decide)]
      rfl
    · rw [BitVec.add_assoc]
      rfl
  rw [jump] at r43
  refine ⟨v,?_,?_,r.bank,r.parsed,⟨rfl,p43.live,p43.frame⟩,r.stack⟩
  · have path := r38.append (r39.append (r40.append (r41.append (r42.append (r43)))))
    simp only [observe,p38.pc,p39.pc,p40.pc,p41.pc,p42.pc,p43.pc,List.cons_append,List.nil_append] at path
    exact path
  · refine ⟨?_,?_,?_,c.tag,c.ambient⟩
    · change t.regs.rbx + t.regs.rbp = _
      rw [c.pos,c.width,position_step]
    · rw [count_step]; rfl
    · change t.regs.r12 + 8 = _
      rw [c.ptr,field_step]

end Quic.DerTime.X86_64
