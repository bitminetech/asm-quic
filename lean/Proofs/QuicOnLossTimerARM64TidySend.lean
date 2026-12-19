import Proofs.QuicOnLossTimerARM64DetectWalk
import Proofs.QuicOnLossTimerTrimFacts
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat}

structure TidyStart (a : Invocation os) (r : Ring) (n : Nat) (m : Bytes) (s : State) : Prop where
  framed : Framed a s
  pc : s.pc = a.b.child .tidy
  link : reg s 30 = a.b.resume os.profile 2
  sp : s.sp = a.b.fp os.profile
  running : s.status = .Running
  metadata : reg s 0 = a.b.connection + 2200
  records : reg s 1 = recordBase a.b r
  view : View a.b (bytes s.mem) m
  shape : RingShape a.b r n (nodeData a.b m)

def tidySendLog (p : Buffers) : List Event :=
  [⟨p.entry + 128, 4, []⟩,
   ⟨p.entry + 132, 4, [(.read, p.connection + 2192,8)]⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩]

theorem tidySendScope (e : Loaded load a) :
    Scoped os.profile a.b (tidySendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.connection + 2192,8) from .inr (.inl (g.connWord (off := 2192) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tidySend (e : Loaded load a)
    (c : Detected a s r n) :
    ∃ t, Runs a (tidySendLog a.b) s t ∧ TidyStart a r n (bytes s.mem) t ∧ DetectSaved a t := by
  have g := e.geometry
  have area := g.connWord (off := 2192) (by decide)
  have fit : (a.b.connection + 2192).toNat + 8 ≤ 2^64 := subvalid g.state area
  have val := (c.shape.words g).1
  have p := c.here
  let u33 := op91226260 s
  have r32 := site32 e p
  have p33 : At a u33 132 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u34 := opf9444a61 u33
  have r33 := site33 e p33 (by change s.mem.canRead (reg s 19+2192) 8 = true;rw [c.conn];exact p.frame.read e _ _ (.inr (.inl area)))
  have p34 : At a u34 136 := by
    refine ⟨?_,p33.live,p33.frame⟩
    change u33.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 := op8b010301 u34
  have r34 := site34 e p34
  have p35 : At a u35 140 := by
    refine ⟨?_,p34.live,p34.frame⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let t := op97fffc8d u35
  have r35 := site35 e p35
  have run := r32.append (r33.append (r34.append (r35)))
  have conn : reg u33 19 = a.b.connection := c.conn
  simp only [observe,conn,List.cons_append,List.nil_append] at run
  refine ⟨t,run,⟨p.frame,?_,?_,?_,p.live,?_,?_,fun _ _ => rfl,c.shape⟩,
    ⟨c.bank,c.state,c.conn,c.vector,c.reserved,c.x25,c.x26,c.x27,c.x28⟩⟩
  · change u35.pc + (-3532) = _
    rw [p35.pc];exact target2 e
  · change u35.pc + 4 = a.b.resume os.profile 2
    rw [p35.pc,resume2,BitVec.add_assoc];rfl
  · rw [← frame_eq _ os];exact c.sp
  · exact congrArg (· + 2200) c.conn
  · change reg s 24 + s.mem.read64 (reg s 19+2192) = _
    rw [c.conn,c.state,read_word _ _ fit,val];rfl

end Quic.OnLossTimer.ARM64
