import Proofs.QuicOnStreamFrameARM64Bits


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def guardLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 84, 4, [(.read, loc, 8)]⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩]

theorem guard (e : Loaded load a) (h : Resolved a s)
    (k : Tested a s 80) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (guardLog a.b (location a.input 48)) s t ∧
      Guarded a t (afterGuard a) ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have pc := k.pc
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have read := readFlags a.input f (mem := bytes s.mem) h.arena
  have p13 := c.atPC (off := 80) pc
  let u14 := op8b19027a s
  have r13 := site20 e p13
  have p14 : At a u14 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u14 26 = pointer a.input := by
    change reg s 19 + reg s 25 = _
    rw [k.slot,k.state]; rfl
  let u15 := opf9401b49 u14
  have r14 := site21 e p14 (by rw [ptr]; exact Framed.read e c.frame _ _ (.inr (.inl f.scope)))
  have p15 : At a u15 88 := by
    refine ⟨?_,c.live,c.frame⟩
    change u14.pc + 4 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 := opf278013f u15
  have r15 := site22 e p15
  have p16 : At a u16 92 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  have r16 := site23 e p16
  have val : reg u15 9 = flags a.input := by
    change s.mem.read64 (reg u14 26 + 48) = _
    rw [ptr]; exact (read_word _ _ f.fit).trans read
  have bit : ConditionHolds .NE u16.pstate = already a.input := by
    change (!((reg u15 9 &&& 256#64) == 0)) = _
    have zero : flags a.input &&& 256#64 = 0#64 ↔ already a.input = false := test_done a.input
    rw [val]
    generalize flags a.input &&& 256#64 = x at zero ⊢
    generalize already a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  have run := (((r13.append r14).append r15).append r16)
  let t := {u16 with pc := (buffers a).entry + BitVec.ofNat 64 (afterGuard a)}
  have eq : op540003a1 u16 = t := by
    unfold op540003a1 t afterGuard
    rw [bit,p16.pc]
    simp only [BitVec.add_assoc]
    split <;> rfl
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    rfl,k.status,k.state,k.output,k.inputAddr,k.payload,k.offset,k.stop,k.slot,ptr⟩,rfl⟩
  simp only [observe,List.cons_append,List.nil_append,ptr] at run
  exact run

end Quic.OnStreamFrame.ARM64
