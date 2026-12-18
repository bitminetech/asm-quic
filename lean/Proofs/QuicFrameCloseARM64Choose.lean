import Proofs.QuicFrameCloseARM64Mark
import Proofs.QuicFrameCloseKind
namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat)
set_option linter.unusedSimpArgs false

def chooseLog (p : Buffers) : List Event :=
  [⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 88, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩]

theorem choose (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 76) :
    ∃ t, Runs a (chooseLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if (if a.b.app then 29 else 28 : Address) = 28 then 104 else 100) ∧
      reg t 0 = a.b.state ∧
      reg t 1 = a.b.now ∧
      reg t 2 = frameBase a.b + 64 := by
  have g := e.geometry
  have hit : inside a.b.input (a.b.request+16) 8 :=
    inside_offset g.event (d := 16) (by change 16 + 8 ≤ 24; decide) (by decide)
  have fit := subvalid g.event hit
  have read := markedKind g c.view e.input
  have rd := Framed.read e c.frame _ 8 (.inl hit)
  rw [← c.request] at rd
  have p19 := c.atPC (off := 76) pc
  let u20 := opaa1303e0 s
  have r19 := site19 e p19
  have p20 : At a u20 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 := opaa1403e1 u20
  have r20 := site20 e p20
  have p21 : At a u21 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change u20.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := op910103e2 u21
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,c.live,c.frame⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := opf9400aa9 u22
  have r22 := site22 e p22 rd
  have p23 : At a u23 92 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := opf100713f u23
  have r23 := site23 e p23
  have p24 : At a u24 96 := by
    refine ⟨?_,c.live,c.frame⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have r24 := site24 e p24
  have val : reg u23 9 = (if a.b.app then 29 else 28 : Address) := by
    change s.mem.read64 (reg s 21 + 16) = _
    rw [c.request,read_word _ _ fit,read]
  have bit : ConditionHolds .EQ u24.pstate = decide ((if a.b.app then 29 else 28 : Address) = 28) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg u23 9) (~~~28#64) true).2 = _
    rw [val]
    cases a.b.app <;> decide
  have req : reg u22 21 = a.b.request := c.request
  have ptr : reg u24 2 = frameBase a.b + 64 := congrArg (· + 64) c.sp
  have path := (((((r19.append r20).append r21).append r22).append r23).append r24)
  let dest := if (if a.b.app then 29 else 28 : Address) = 28 then 104 else 100
  let t := {u24 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.now,c.request⟩,rfl,rfl,c.state,c.now,ptr⟩
  have eq : op54000040 u24 = t := by
    unfold op54000040 t dest
    rw [bit,p24.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,req] at path
  exact path

end Quic.FrameClose.ARM64
