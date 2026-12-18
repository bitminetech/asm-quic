import Proofs.QuicOnStreamFrameX86Stage

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def wireLog (p : Buffers) : List Event :=
  [⟨p.entry + 108, 3, []⟩,
   ⟨p.entry + 111, 4, [(.read, p.request, 8)]⟩,
   ⟨p.entry + 115, 3, []⟩,
   ⟨p.entry + 118, 5, []⟩,
   ⟨p.entry + 123, 3, []⟩,
   ⟨p.entry + 126, 5, [(.write, frameBase p - 8, 8)]⟩]

theorem wire (e : Loaded load a) {m : Bytes} (k : Guarded a s 108)
    (v : View a.b (bytes s.mem) m)
    (ans : wordAt (bytes s.mem) (a.b.output+8) = wordAt m (a.b.output+8))
    (st : Staged a.input os.profile (bytes s.mem)) :
    ∃ t, Runs a (wireLog (buffers a)) s t ∧ Limiting a m t := by
  have c := k.base
  have g := e.geometry
  have pos : frameBase (buffers a) + 16 = a.b.limitArgs os.profile := by
    rw [limitPos,argPos]
    cases os <;> rfl
  have req := requestCell g 0 (by decide) (by decide)
  rw [BitVec.add_zero] at req
  have fit := req.fit
  have read := (Framed.requestSame e c.frame).connWord a.input g
  have p28 := c.atPC k.pc
  let u29 := op4889ef s
  have r28 := site28 e p28
  have p29 : At a u29 111 := by
    refine ⟨?_,p28.live,p28.frame⟩
    change s.rip + 3 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  let u30 := op498b3424 u29
  have r29 := site29 e p29
  have p30 : At a u30 115 := by
    refine ⟨?_,p29.live,p29.frame⟩
    change u29.rip + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  let u31 := op4c01fe u30
  have r30 := site30 e p30
  have p31 : At a u31 118 := by
    refine ⟨?_,p30.live,p30.frame⟩
    change u30.rip + 3 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  let u32 := op488d542410 u31
  have r31 := site31 e p31
  have p32 : At a u32 123 := by
    refine ⟨?_,p31.live,p31.frame⟩
    change u31.rip + 5 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  let u33 := op4c89f1 u32
  have r32 := site32 e p32
  have p33 : At a u33 126 := by
    refine ⟨?_,p32.live,p32.frame⟩
    change u32.rip + 3 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have run := r28.append (r29.append (r30.append (r31.append (r32))))
  let t := ope8ddfeffff u33
  have call := site33 e p33 (by rw [p33.pc,limit_target e]; exact limit_canonical e)
  have target : t.rip = a.b.limitsEntry := by
    unfold t ope8ddfeffff; dsimp only
    rw [p33.pc]; exact limit_target e
  have resume : u33.rip + 5 = a.b.limitsResume os.profile := by
    rw [p33.pc,BitVec.add_assoc]
    cases os <;> rfl
  have path := run.append call

  have owner : t.regs.rsi = connection a.input := by
    change s.mem.readSize .q (s.regs.r12 + 0) + s.regs.r15 = _
    rw [k.state,k.inputAddr,show a.b.request + 0 = a.b.request by bv_omega,read_word _ _ fit,read,BitVec.add_comm]
    rfl
  have receive : t.regs.rdx = a.b.limitArgs os.profile := by
    change s.regs.rsp + 16 = _
    rw [c.sp,pos]
  have ctl : Control a m u33 := ⟨c.sp,c.frame,v,c.spill⟩
  obtain ⟨frame,view',spill',link,stored⟩ := nested_return e ctl (t := t) (a.b.limitsResume os.profile)
    (by rw [← resume]; rfl)
  refine ⟨t,?_,frame,view',spill',c.live,c.ambient,
    (congrArg (· - 8) c.sp).trans (child_stack a),k.state,k.output,k.inputAddr,k.payload,k.stop,
    target,?_,k.ptr,owner,receive,k.output,?_,k.ptr,?_⟩
  · have src : u29.regs.r12 = (buffers a).request := k.inputAddr
    have sp' : u33.regs.rsp = frameBase (buffers a) := c.sp
    simp only [observe,List.cons_append,List.nil_append,p28.pc,p29.pc,p30.pc,p31.pc,p32.pc,p33.pc,
      Ea.addr,Ea.offset,Regs.get,src,sp',show ∀ x : Address, x + 0 = x from fun x => BitVec.add_zero x,Bool.false_eq_true,if_false] at path
    exact path
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [c.sp]; exact link
  · rw [stored,stackKeeps g (nested_cell e).1.read]; exact ans
  · have lo : (frameBase (buffers a)-8).toNat+8 ≤ (a.b.limitArgs os.profile).toNat := by
      rw [(nested_cell e).2]
      have eq : frameBase (buffers a) = a.b.args os.profile := by
        cases os <;> exact (BitVec.add_zero _).symm
      rw [eq]
      exact (limitLocals g).1.lo
    have right := (limitLocals g).2.2
    rw [stored]
    change RxLimits.Request.mk (wordAt _ (a.b.limitArgs os.profile + 0#64))
      (wordAt _ (a.b.limitArgs os.profile + 8)) = _
    rw [BitVec.add_zero,wordPreserved _ _ _ _ (.inl lo),wordPreserved _ _ _ _ (.inl (by omega))]
    change RxLimits.Request.mk (wordAt (bytes s.mem) (a.b.limitArgs os.profile + 0#64))
      (wordAt (bytes s.mem) (a.b.limitArgs os.profile + 8)) = _ at st
    rw [BitVec.add_zero] at st
    exact st

def prepareLog (os : OS) (p : Buffers) := stageLog os p ++ wireLog p

theorem prepare (e : Loaded load a) (k : Guarded a s 93) :
    ∃ t, Runs a (prepareLog os (buffers a)) s t ∧ Limiting a (bytes s.mem) t := by
  obtain ⟨u,r,k',v,ans,st⟩ := stagePair e k
  obtain ⟨t,run,ready⟩ := wire e k' v ans st
  exact ⟨t,r.append run,ready⟩

end Quic.OnStreamFrame.X86_64
