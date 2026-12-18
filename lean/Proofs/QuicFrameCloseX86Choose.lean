import Proofs.QuicFrameCloseX86Mark
import Proofs.QuicFrameCloseKind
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


open Quic.HeapAlloc.Registered (inside_offset offset_nat)
set_option linter.unusedSimpArgs false

theorem invoke_pc (e : Loaded load a) : canonical (a.b.entry + 79) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,
    by simp [Buffers.images],e.geometry.site (d := 79) (by change 79 < (fetchImage os.profile).length; cases os <;> decide)⟩).2

def chooseLog (p : Buffers) : List Event :=
  [⟨p.entry + 57, 3, []⟩,
   ⟨p.entry + 60, 3, []⟩,
   ⟨p.entry + 63, 3, []⟩,
   ⟨p.entry + 66, 6, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 72, 2, []⟩]

theorem choose (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 57) :
    ∃ t, Runs a (chooseLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if (if a.b.app then 29 else 28 : Address) = 28 then 79 else 74) ∧
      t.regs.rdi = a.b.state ∧
      t.regs.rsi = a.b.now ∧
      t.regs.rdx = frameBase a.b := by
  have g := e.geometry
  have hit : inside a.b.input (a.b.request+16) 8 :=
    inside_offset g.event (d := 16) (by change 16 + 8 ≤ 24; decide) (by decide)
  have fit := subvalid g.event hit
  have read := markedKind g c.view e.input
  have p17 := c.atPC (off := 57) pc
  let u18 := op4889df s
  have r17 := site17 e p17
  have p18 : At a u18 60 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  let u19 := op4889ee u18
  have r18 := site18 e p18
  have p19 : At a u19 63 := by
    refine ⟨?_,c.live,c.frame⟩
    change u18.rip + 3 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  let u20 := op4889e2 u19
  have r19 := site19 e p19
  have p20 : At a u20 66 := by
    refine ⟨?_,c.live,c.frame⟩
    change u19.rip + 3 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 := op49837c24101c u20
  have r20 := site20 e p20
  have p21 : At a u21 72 := by
    refine ⟨?_,c.live,c.frame⟩
    change u20.rip + 6 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  have r21 := site21 e p21
  have val : u20.mem.readSize .q (u20.regs.r12+16) = (if a.b.app then 29 else 28 : Address) := by
    change s.mem.readSize .q (s.regs.r12+16) = _
    rw [c.request,read_word _ _ fit,read]
  have bit : Cc.e.eval u21.flags = decide ((if a.b.app then 29 else 28 : Address) = 28) := by
    change Cc.e.eval (Flags.sub .q (u20.mem.readSize .q (u20.regs.r12+16)) 28 u20.flags) = _
    rw [Quic.RxLimits.X86_64.cmp_e,val]
  have req : u20.regs.r12 = a.b.request := c.request
  have ptr : u21.regs.rdx = frameBase a.b := c.sp
  have path := ((((r17.append r18).append r19).append r20).append r21)
  let dest := if (if a.b.app then 29 else 28 : Address) = 28 then 79 else 74
  let t := {u21 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,rfl,c.state,c.now,ptr⟩
  have eq : op7405 u21 = t := by
    unfold op7405 t dest
    rw [bit,p21.pc]
    simp only [decide_eq_true_eq]
    by_cases h : (if a.b.app then 29 else 28 : Address) = 28
    · have dst : (buffers a).entry + BitVec.ofNat 64 72 + 2 + 5 =
          a.b.entry + 79 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,invoke_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p17.pc,p18.pc,p19.pc,p20.pc,p21.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,req] at path
  exact path

end Quic.FrameClose.X86_64
