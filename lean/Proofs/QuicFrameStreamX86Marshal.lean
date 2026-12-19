import Proofs.QuicFrameStreamX86Fill

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


structure Marshalled (a : Invocation os) (h : Header) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (argsWords a.input.q h)
  answer : decoded a.input = some h
  output : s.regs.r12 = a.b.output
  arg : s.regs.rdi = a.b.state
  req : s.regs.rsi = a.b.inner.request
  payload : s.regs.rdx = (a.b.receiver h).data
  dest : s.regs.rcx = a.b.output
  next : wordAt (bytes s.mem) (frameBase a.b) = BitVec.ofNat 64 h.next

def marshalLog (p : Buffers) : List Event :=
  [⟨p.entry + 206, 4, []⟩,
   ⟨p.entry + 210, 3, []⟩,
   ⟨p.entry + 213, 5, []⟩,
   ⟨p.entry + 218, 5, []⟩,
   ⟨p.entry + 223, 3, []⟩]

theorem marshal (e : Loaded load a) {h : Header} (d : Filled a h s) (p59 : At a s 206) :
    ∃ t, Runs a (marshalLog (buffers a)) s t ∧ Marshalled a h t ∧ At a t 226 := by
  have c := d.base
  have bound := baseMask e.geometry d.answer
  have addr : a.b.inner.request = frameBase (buffers a) + 32 := by rw [e.geometry.receiverArgs,args_eq]
  let u60 := op4983e2f8 s
  have r59 := site59 e p59
  have p60 : At a u60 210 := by
    refine ⟨?_,p59.live,p59.frame⟩
    change s.rip + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  let u61 := op4889df u60
  have r60 := site60 e p60
  have p61 : At a u61 213 := by
    refine ⟨?_,p60.live,p60.frame⟩
    change u60.rip + 3 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  let u62 := op488d742420 u61
  have r61 := site61 e p61
  have p62 : At a u62 218 := by
    refine ⟨?_,p61.live,p61.frame⟩
    change u61.rip + 5 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  let u63 := op4a8d541500 u62
  have r62 := site62 e p62
  have p63 : At a u63 223 := by
    refine ⟨?_,p62.live,p62.frame⟩
    change u62.rip + 5 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  let u64 := op4c89e1 u63
  have r63 := site63 e p63
  have p64 : At a u64 226 := by
    refine ⟨?_,p63.live,p63.frame⟩
    change u63.rip + 3 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have run := r59.append (r60.append (r61.append (r62.append (r63))))
  simp only [observe,p59.pc,p60.pc,p61.pc,p62.pc,p63.pc,List.cons_append,List.nil_append] at run
  refine ⟨u64,run,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,d.words,d.answer,
    d.output,d.state,?_,?_,d.output,d.next⟩,p64⟩
  · change s.regs.rsp + 32 = _
    rw [c.sp,addr]
  · change s.regs.rbp + (s.regs.r10 &&& 18446744073709551608#64) = _
    rw [d.packet,d.cursor,bound]
    rfl

def stageLog (p : Buffers) :=
  countLog p ++ splitLog p ++ fillLog p ++ marshalLog p

theorem stageArgs (e : Loaded load a) {h : Header} (d : Chosen a h s)
    (p : At a s 174) :
    ∃ t, Runs a (stageLog (buffers a)) s t ∧ Marshalled a h t ∧ At a t 226 := by
  obtain ⟨u,r,x,px⟩ := writeCount e d p
  obtain ⟨v,r',y,py⟩ := splitFields e x px
  obtain ⟨w,r'',z,pz⟩ := fill e y py
  obtain ⟨t,last,ready,pt⟩ := marshal e z pz
  exact ⟨t,((r.append r').append r'').append last,ready,pt⟩

end Quic.FrameStream.X86_64
