import Proofs.QuicOnStopSendingARM64Bits


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def guardLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 48, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩]

theorem guard (e : Loaded load a) (h : Resolved a s)
    (k : Tested a s 44) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (guardLog a.b (location a.input 48)) s t ∧
      Guarded a t (afterGuard a) ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have pc := k.pc
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have read := readFlags a.input f (mem := bytes s.mem) h.arena
  have p11 := c.atPC (off := 44) pc
  let u12 := op8b09026a s
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u12 10 = pointer a.input := by
    change reg s 19 + reg s 9 = _
    rw [k.slot,k.state]; rfl
  let u13 := opf9401949 u12
  have r12 := site12 e p12 (by rw [ptr]; exact Framed.read e c.frame _ _ (.inr (.inl f.scope)))
  have p13 : At a u13 52 := by
    refine ⟨?_,c.live,c.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := opf275013f u13
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,c.live,c.frame⟩
    change u13.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have r14 := site14 e p14
  have val : reg u13 9 = flags a.input := by
    change s.mem.read64 (reg u12 10 + 48) = _
    rw [ptr]; exact (read_word _ _ f.fit).trans read
  have bit : ConditionHolds .NE u14.pstate = already a.input := by
    change (!((reg u13 9 &&& 2048#64) == 0)) = _
    have zero : flags a.input &&& 2048#64 = 0#64 ↔ already a.input = false := test_reset a.input
    rw [val]
    generalize flags a.input &&& 2048#64 = x at zero ⊢
    generalize already a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  have run := (((r11.append r12).append r13).append r14)
  let t := {u14 with pc := (buffers a).entry + BitVec.ofNat 64 (afterGuard a)}
  have eq : op54000181 u14 = t := by
    unfold op54000181 t afterGuard
    rw [bit,p14.pc]
    simp only [BitVec.add_assoc]
    split <;> rfl
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,
    rfl,k.status,k.state,k.output,k.errorCode,ptr,val⟩,rfl⟩
  simp only [observe,List.cons_append,List.nil_append,ptr] at run
  exact run

end Quic.OnStopSending.ARM64
