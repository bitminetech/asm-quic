import Proofs.QuicOnResetStreamARM64Guard
import Proofs.QuicOnResetStreamLimitWords


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem limit_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 92 + (-876) = (buffers a).limitsEntry := by
  have h := call_target e e.link.limits (-784) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.limits.symm

theorem Framed.requestSame (e : Loaded load a) (f : Framed a s) :
    InputSame a.b (bytes s.mem) (original a) :=
  fun v h => f.outside v (e.geometry.eventProtected h)

structure Limiting (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  sp : s.sp = a.b.childSP os.profile
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  inputAddr : reg s 21 = a.b.request
  pc : s.pc = a.b.limitsEntry
  link : reg s 30 = a.b.limitsResume os.profile
  slot : reg s 0 = pointer a.input
  owner : reg s 1 = connection a.input
  receive : reg s 2 = a.b.request + 24
  dest : reg s 3 = a.b.output
  ptr : reg s 22 = pointer a.input
  connAddr : reg s 23 = connection a.input
  offsetWord : wordAt (bytes s.mem) (a.b.output+8) = wordAt m (a.b.output+8)

def prepareLog (p : Buffers) : List Event :=
  [⟨p.entry + 68, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩]

theorem prepare (e : Loaded load a) (k : Guarded a s 68) :
    ∃ t, Runs a (prepareLog (buffers a)) s t ∧ Limiting a (bytes s.mem) t := by
  have c := k.base
  have pc := k.pc
  have g := e.geometry
  have fit := subvalid g.event g.requestWords.1
  have read := (Framed.requestSame e c.frame).connWord a.input g
  have p17 := c.atPC (off := 68) pc
  let u18 := opf94002a9 s
  have r17 := site17 e p17 (by rw [k.inputAddr,show a.b.request + 0 = a.b.request by bv_omega]; exact Framed.read e c.frame _ _ (.inl g.requestWords.1))
  have p18 : At a u18 72 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  let u19 := op8b090277 u18
  have r18 := site18 e p18
  have p19 : At a u19 76 := by
    refine ⟨?_,c.live,c.frame⟩
    change u18.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  let u20 := opaa1603e0 u19
  have r19 := site19 e p19
  have p20 : At a u20 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change u19.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 := opaa1703e1 u20
  have r20 := site20 e p20
  have p21 : At a u21 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change u20.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := op910062a2 u21
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,c.live,c.frame⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := opaa1403e3 u22
  have r22 := site22 e p22
  have p23 : At a u23 92 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have r23 := site23 e p23
  let t := op97ffff25 u23
  have target : t.pc = a.b.limitsEntry := by
    unfold t op97ffff25; dsimp only
    rw [p23.pc]; exact limit_target e
  have resume : u23.pc + 4 = a.b.limitsResume os.profile := by
    rw [p23.pc,BitVec.add_assoc]
    cases os <;> rfl
  have owner : reg t 1 = connection a.input := by
    change reg s 19 + s.mem.read64 (reg s 21 + 0) = _
    rw [k.state,k.inputAddr,show a.b.request + 0 = a.b.request by bv_omega,read_word _ _ fit,read]
    rfl
  have receive : reg t 2 = a.b.request + 24 := by
    change reg s 21 + 24 = _
    rw [k.inputAddr]
  have run := ((((((r17.append r18).append r19).append r20).append r21).append r22).append r23)
  refine ⟨t,?_,c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.sp.trans (child_stack a),k.state,k.output,k.inputAddr,target,resume,k.ptr,owner,
    receive,k.output,k.ptr,owner,rfl⟩
  have req : reg s 21 = (buffers a).request := k.inputAddr
  simp only [observe,List.cons_append,List.nil_append,req,
    show (buffers a).request + 0 = (buffers a).request by bv_omega] at run
  exact run

end Quic.OnResetStream.ARM64
