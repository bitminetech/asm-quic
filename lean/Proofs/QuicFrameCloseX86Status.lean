import Proofs.QuicFrameCloseX86DecoderRun
import Proofs.QuicRxLimitsX86_64Flags
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem exit_pc (e : Loaded load a) : canonical (a.b.entry + 91) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 91) (by change 91 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

theorem logic_ne (v : Address) (u : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q v u f) = decide (v ≠ 0) := by
  change (!(Cc.e.eval (Flags.logic .q v u f))) = _
  rw [Quic.RxLimits.X86_64.logic_e]
  simp

set_option linter.unusedSimpArgs false

def checkStatusLog (p : Buffers) : List Event :=
  [⟨p.entry + 27, 3, []⟩,
   ⟨p.entry + 30, 2, []⟩]

theorem checkStatus (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 27)
    {val : Address} (seen : s.regs.rax = val) :
    ∃ t, Runs a (checkStatusLog (buffers a)) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if val ≠ 0 then 91 else 32) ∧
      t.regs.rax = val := by
  have p10 := c.atPC (off := 27) pc
  let u11 := op4885c0 s
  have r10 := site10 e p10
  have p11 : At a u11 30 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have r11 := site11 e p11
  have bit : Cc.ne.eval u11.flags = decide (val ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = _
    rw [seen,BitVec.and_self,logic_ne]
  have path := (r10.append r11)
  let dest := if val ≠ 0 then 91 else 32
  let t := {u11 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,rfl,seen⟩
  have eq : op753b u11 = t := by
    unfold op753b t dest
    rw [bit,p11.pc]
    simp only [decide_eq_true_eq]
    by_cases h : val ≠ 0
    · have dst : (buffers a).entry + BitVec.ofNat 64 30 + 2 + 59 =
          a.b.entry + 91 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,exit_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p10.pc,p11.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,buffers] at path
  exact path

end Quic.FrameClose.X86_64
