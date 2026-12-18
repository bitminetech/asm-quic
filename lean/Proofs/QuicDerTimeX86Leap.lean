import Proofs.QuicDerTimeX86Centuries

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

variable {n : Nat}

theorem leapFlag (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .d (Value.trunc .d v &&& 3) u f) =
      decide (v &&& 3#64 = 0#64) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,
    BitVec.and_assoc]

theorem leapSet (v : Address) (flag : Bool) :
    Value.trunc .d (Value.trunc .d (Value.trunc .b (Value.writeView .b v
      (if flag then 1 else 0)))+28) = (if flag then 1#64 else 0#64) + 28 := by
  cases flag <;> simp [Value.trunc,Value.writeView,Size.mask,BitVec.and_assoc,BitVec.and_or_distrib_right]

def leapLog (b : Buffers) : List Event :=
  [⟨b.entry + 291,5,[]⟩,
   ⟨b.entry + 296,3,[]⟩,
   ⟨b.entry + 299,3,[]⟩,
   ⟨b.entry + 302,3,[]⟩]

theorem leapDays (e : Loaded load a) (c : Selected a s n 291)
    (feb : value a.input n 1 = 2#64) :
    ∃ t, Runs a (leapLog a.b) s t ∧ Limited a t n 305 := by
  have eq : (if (selectYear (yearWord a.input n) &&& 3#64) = 0#64 then 1#64 else 0#64) + 28 =
      dayWord a.input n := by
    unfold dayWord
    rw [feb]
    exact february _
  have h := c.fields.live
  have p := h.atPC
  let u77 := opa903000000 s
  have r76 := site76 e p
  have p77 : At a u77 296 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u78 := op0f94c0 u77
  have r77 := site77 e p77
  have p78 : At a u78 299 := by
    refine ⟨?_,p77.live,p77.frame⟩
    change u77.rip + 3 = _
    rw [p77.pc,BitVec.add_assoc]
    rfl
  let u79 := op0fb6c0 u78
  have r78 := site78 e p78
  have p79 : At a u79 302 := by
    refine ⟨?_,p78.live,p78.frame⟩
    change u78.rip + 3 = _
    rw [p78.pc,BitVec.add_assoc]
    rfl
  let u80 := op83c01c u79
  have r79 := site79 e p79
  have p80 : At a u80 305 := by
    refine ⟨?_,p79.live,p79.frame⟩
    change u79.rip + 3 = _
    rw [p79.pc,BitVec.add_assoc]
    rfl
  have run := r76.append (r77.append (r78.append (r79)))
  simp only [observe,p.pc,p77.pc,p78.pc,p79.pc,List.cons_append,List.nil_append] at run
  refine ⟨u80,run,⟨⟨⟨p80.pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,?_⟩
  change Value.trunc .d (Value.trunc .d (Value.trunc .b (Value.writeView .b s.regs.rax
    (if Cc.e.eval (Flags.logic .d (Value.trunc .d s.regs.rax &&& 3) s.undefBit.1 s.flags)
      then 1 else 0)))+28) = _
  rw [leapSet,leapFlag,c.selected]
  simp only [decide_eq_true_eq]
  exact eq

theorem leapScope (e : Loaded load a) :
    Scoped os.profile a.b (leapLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 291) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 299) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 302) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
