import Proofs.QuicOnStreamFrameARM64Stage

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

def wireLog (p : Buffers) : List Event :=
  [⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, [(.read, p.request, 8)]⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, []⟩]

theorem wire (e : Loaded load a) {m : Bytes} (k : Guarded a s 104)
    (v : View a.b (bytes s.mem) m)
    (ans : wordAt (bytes s.mem) (a.b.output+8) = wordAt m (a.b.output+8))
    (st : Staged a.input os.profile (bytes s.mem)) :
    ∃ t, Runs a (wireLog (buffers a)) s t ∧ Limiting a m t := by
  have c := k.base
  have g := e.geometry
  have pos : frameBase (buffers a) + 96 = a.b.limitArgs os.profile := by
    rw [limitPos,argPos]
    cases os <;> rfl
  have req := requestCell g 0 (by decide) (by decide)
  rw [BitVec.add_zero] at req
  have fit := req.fit
  have read := (Framed.requestSame e c.frame).connWord a.input g
  have p26 := c.atPC k.pc
  let u27 := opaa1a03e0 s
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine ⟨?_,p26.live,p26.frame⟩
    change s.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := opf9400289 u27
  have r27 := site27 e p27 (by rw [show reg u27 20 = a.b.request from k.inputAddr,show a.b.request + 0 = a.b.request by bv_omega]; exact Framed.read e c.frame _ _ (.inl req.hit))
  have p28 : At a u28 112 := by
    refine ⟨?_,p27.live,p27.frame⟩
    change u27.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  let u29 := op8b090261 u28
  have r28 := site28 e p28
  have p29 : At a u29 116 := by
    refine ⟨?_,p28.live,p28.frame⟩
    change u28.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  let u30 := op910183e2 u29
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,p29.live,p29.frame⟩
    change u29.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  let u31 := opaa1603e3 u30
  have r30 := site30 e p30
  have p31 : At a u31 124 := by
    refine ⟨?_,p30.live,p30.frame⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have run := r26.append (r27.append (r28.append (r29.append (r30))))
  let t := op97ffffb9 u31
  have call := site31 e p31
  have target : t.pc = a.b.limitsEntry := by
    unfold t op97ffffb9; dsimp only
    rw [p31.pc]; exact limit_target e
  have resume : u31.pc + 4 = a.b.limitsResume os.profile := by
    rw [p31.pc,BitVec.add_assoc]
    cases os <;> rfl
  have path := run.append call

  have owner : reg t 1 = connection a.input := by
    change reg s 19 + s.mem.read64 (reg s 20 + 0) = _
    rw [k.state,k.inputAddr,show a.b.request + 0 = a.b.request by bv_omega,read_word _ _ fit,read]
    rfl
  have receive : reg t 2 = a.b.limitArgs os.profile := by
    change s.sp + 96 = _
    rw [c.sp,pos]
  refine ⟨t,?_,c.frame,v,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.sp.trans (child_stack a),k.state,k.output,k.inputAddr,k.payload,k.offset,k.stop,
    target,resume,k.ptr,owner,receive,k.output,k.slot,k.ptr,ans,st⟩
  have src : reg u27 20 = (buffers a).request := k.inputAddr
  simp only [observe,List.cons_append,List.nil_append,src,show ∀ x : Address, x + 0 = x from fun x => BitVec.add_zero x] at path
  exact path

def prepareLog (os : OS) (p : Buffers) := stageLog os p ++ wireLog p

theorem prepare (e : Loaded load a) (k : Guarded a s 96) :
    ∃ t, Runs a (prepareLog os (buffers a)) s t ∧ Limiting a (bytes s.mem) t := by
  obtain ⟨u,r,k',v,ans,st⟩ := stagePair e k
  obtain ⟨t,run,ready⟩ := wire e k' v ans st
  exact ⟨t,r.append run,ready⟩

end Quic.OnStreamFrame.ARM64
