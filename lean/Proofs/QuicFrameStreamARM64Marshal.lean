import Proofs.QuicFrameStreamARM64Fill

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


structure Marshalled (a : Invocation os) (h : Header) (s : State) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (argsWords a.input.q h)
  answer : decoded a.input = some h
  output : reg s 21 = a.b.output
  arg : reg s 0 = a.b.state
  req : reg s 1 = a.b.inner.request
  payload : reg s 2 = (a.b.receiver h).data
  dest : reg s 3 = a.b.output
  next : reg s 23 = BitVec.ofNat 64 h.next

def marshalLog (p : Buffers) : List Event :=
  [⟨p.entry + 204, 4, []⟩,
   ⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 212, 4, []⟩,
   ⟨p.entry + 216, 4, []⟩,
   ⟨p.entry + 220, 4, []⟩]

theorem marshal (e : Loaded load a) {h : Header} (d : Filled a h s) (p51 : At a s 204) :
    ∃ t, Runs a (marshalLog (buffers a)) s t ∧ Marshalled a h t ∧ At a t 224 := by
  have c := d.base
  have bound := baseMask e.geometry d.answer
  have addr : a.b.inner.request = frameBase (buffers a) + 64 := by rw [e.geometry.receiverArgs,args_eq]
  let u52 := op927df129 s
  have r51 := site51 e p51
  have p52 : At a u52 208 := by
    refine ⟨?_,p51.live,p51.frame⟩
    change s.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 := opaa1303e0 u52
  have r52 := site52 e p52
  have p53 : At a u53 212 := by
    refine ⟨?_,p52.live,p52.frame⟩
    change u52.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  let u54 := op910103e1 u53
  have r53 := site53 e p53
  have p54 : At a u54 216 := by
    refine ⟨?_,p53.live,p53.frame⟩
    change u53.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  let u55 := op8b090282 u54
  have r54 := site54 e p54
  have p55 : At a u55 220 := by
    refine ⟨?_,p54.live,p54.frame⟩
    change u54.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := opaa1503e3 u55
  have r55 := site55 e p55
  have p56 : At a u56 224 := by
    refine ⟨?_,p55.live,p55.frame⟩
    change u55.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have run := r51.append (r52.append (r53.append (r54.append (r55))))
  refine ⟨u56,run,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,d.words,d.answer,
    d.output,d.state,?_,?_,d.output,d.next⟩,p56⟩
  · change s.sp + 64 = _
    rw [c.sp,addr]
  · change reg s 20 + (reg s 9 &&& 18446744073709551608#64) = _
    rw [d.packet,d.cursor,bound]
    rfl

def stageLog (p : Buffers) :=
  countLog p ++ splitLog p ++ fillLog p ++ marshalLog p

theorem stageArgs (e : Loaded load a) {h : Header} (d : Chosen a h s)
    (p : At a s 184) :
    ∃ t, Runs a (stageLog (buffers a)) s t ∧ Marshalled a h t ∧ At a t 224 := by
  obtain ⟨u,r,x,px⟩ := writeCount e d p
  obtain ⟨v,r',y,py⟩ := splitFields e x px
  obtain ⟨w,r'',z,pz⟩ := fill e y py
  obtain ⟨t,last,ready,pt⟩ := marshal e z pz
  exact ⟨t,((r.append r').append r'').append last,ready,pt⟩

end Quic.FrameStream.ARM64
