import Proofs.QuicOnStreamFrameClip
import Proofs.QuicSegmentAddARM64Compare
import Proofs.QuicOnStreamFrameARM64Decision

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

structure Clipped (a : Invocation os) (s : State) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  state : reg s 19 = a.b.state
  output : reg s 22 = a.b.output
  inputAddr : reg s 20 = a.b.request
  payload : reg s 21 = a.b.data
  offset : reg s 23 = first a.input
  stop : reg s 24 = Registered.stop a.input
  slot : reg s 25 = selected a.input
  current : reg s 9 = cursor a.input

def afterClip (a : Invocation os) :=
  if a.input.size.stop ≤ Registered.start a.input then 208 else 156

def clipLog (p : Buffers) (loc : Address) (_moved : Bool) : List Event :=
  [⟨p.entry + 136, 4, [(.read, loc, 8)]⟩,
   ⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 152, 4, []⟩]

theorem clip (e : Loaded load a) (k : Assessed a s 136)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (h : CheckedLimits a.input (bytes s.mem)) :
    ∃ t, Runs a (clipLog a.b (location a.input 312) (decide (a.input.size.offset < Registered.start a.input))) s t ∧
      Clipped a t (afterClip a) ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have f := field a.input e.geometry nz 312 (by decide) (by decide)
  have read := doneRead a.input f h ok
  have p := c.atPC k.pc
  let u35 := opf9409f49 s
  have r34 := site34 e p (by rw [k.ptr]; exact Framed.read e c.frame _ _ (.inr (.inl f.scope)))
  have p35 : At a u35 140 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u36 := opeb0902ff u35
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,p35.live,p35.frame⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  let u37 := op9a8922e9 u36
  have r36 := site36 e p36
  have p37 : At a u37 148 := by
    refine ⟨?_,p36.live,p36.frame⟩
    change u36.pc + 4 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  let u38 := opeb18013f u37
  have r37 := site37 e p37
  have p38 : At a u38 152 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change u37.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have run := r34.append (r35.append (r36.append (r37)))

  have done : reg u35 9 = doneWord a.input := by
    change s.mem.read64 (reg s 26 + 312) = _
    rw [k.ptr,show pointer a.input + 312 = location a.input 312 by rfl,read_word _ _ f.fit,read]
  have cond : ConditionHolds .CS u36.pstate = decide (delivered a.input ≤ a.input.size.offset) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 23) (~~~(reg u35 9)) true).2 = _
    rw [k.offset,done,Quic.SegmentAdd.ARM64.unsignedGE,firstNat,doneNat]
  have cur : reg u38 9 = cursor a.input := by
    change (if ConditionHolds .CS u36.pstate then reg s 23 else reg u35 9) = _
    rw [cond,done,k.offset]
    by_cases b : delivered a.input ≤ a.input.size.offset
    · rw [if_pos (decide_eq_true b),cursorOfLE _ b]
    · rw [if_neg (by simp [b]),cursorOfGE _ (by omega)]
  have ge : ConditionHolds .CS u38.pstate = decide (a.input.size.stop ≤ Registered.start a.input) := by
    change ConditionHolds .CS (AddWithCarry64 (reg u38 9) (~~~(reg s 24)) true).2 = _
    rw [cur,k.stop,Quic.SegmentAdd.ARM64.unsignedGE,cursorNat,endNat _ small]
  let t := {u38 with pc := (buffers a).entry + BitVec.ofNat 64 (afterClip a)}
  have eq : op540001c2 u38 = t := by
    unfold op540001c2 t afterClip
    rw [ge,p38.pc]
    by_cases hit : a.input.size.stop ≤ Registered.start a.input <;> simp [hit,BitVec.add_assoc]
  have path := run.append (site38 e p38)
  rw [eq] at path
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    rfl,k.state,k.output,k.inputAddr,k.payload,k.offset,k.stop,k.slot,cur⟩,rfl⟩
  simp only [observe,List.cons_append,List.nil_append,k.ptr] at path
  exact path

end Quic.OnStreamFrame.ARM64
