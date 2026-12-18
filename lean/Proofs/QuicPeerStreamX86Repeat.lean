import Proofs.QuicPeerStreamX86Bump

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i : Nat}

theorem repeat_pc (e : Loaded load a) : canonical (a.b.entry + 140) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 140) (by change 140 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

def repeatTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 185, 3, []⟩,
   ⟨p.entry + 188, 2, []⟩]

theorem repeatTest (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 185)
    (bit : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)) (limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input))
    (cur : s.regs.r14 = BitVec.ofNat 64 i) (zero : s.regs.rax = 0) (bound : i ≤ 2^60) :
    ∃ t, Runs a (repeatTestLog (buffers a)) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if i ≤ ordinal a.input then 140 else 190) ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧ t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) ∧
      t.regs.r14 = BitVec.ofNat 64 i ∧ t.regs.rax = 0 := by
  have cmp : BitVec.ofNat 64 i ≤ BitVec.ofNat 64 (ordinal a.input) ↔ i ≤ ordinal a.input := by
    have := ordinalBound a.input
    simp only [BitVec.le_def,BitVec.toNat_ofNat]
    omega
  have p50 := c.atPC (off := 185) pc
  let u51 := op4d39f4 s
  have r50 := site50 e p50
  have p51 : At a u51 188 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  have r51 := site51 e p51
  have test : Cc.ae.eval u51.flags = decide (i ≤ ordinal a.input) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r12 s.regs.r14 s.flags) = _
    rw [Quic.RxLimits.X86_64.cmp_ae,limit,cur]
    simp only [cmp]
  have path := r50.append r51
  let dest := if i ≤ ordinal a.input then 140 else 190
  let t := {u51 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,bit,limit,cur,zero⟩
  have eq : op73ce u51 = t := by
    unfold op73ce t dest
    rw [test,p51.pc]
    simp only [decide_eq_true_eq]
    by_cases h : i ≤ ordinal a.input
    · have dst : (buffers a).entry + BitVec.ofNat 64 188 + 2 + (-50) = a.b.entry + 140 := by
        unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,repeat_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,p50.pc,p51.pc,List.cons_append,List.nil_append] at path
  exact path

end Quic.PeerStream.X86_64
