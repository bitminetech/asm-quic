import Proofs.QuicStreamResetLocalX86Alu
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


def decisionTrace (p : Buffers) (stream : Nat) :=
  recordTrace p stream ++ [(⟨addr p.entry 21,6,[]⟩ : Event),(⟨addr p.entry 27,2,[]⟩ : Event)]

def updateTrace (p : Buffers) (stream : Nat) (done : Bool) : List Event :=
  [(⟨addr p.entry 29,6,[]⟩ : Event)] ++ [(⟨addr p.entry 35,6,[]⟩ : Event),(⟨addr p.entry 41,2,[]⟩ : Event)] ++ (if done then [] else [(⟨addr p.entry 43,6,[]⟩ : Event)]) ++
    [(⟨addr p.entry 49,4,[]⟩ : Event)] ++ [(⟨addr p.entry 53,4,[(.write,p.state + BitVec.ofNat 64 (StreamDrop.flagsField stream),8)]⟩ : Event)]

theorem decidePath (e : Loaded l a) :
    let p := buffers a
    let f := flags (original a) (origin a)
    ∃ t, Steps p.entry (decisionTrace p (origin a)) a.initial t ∧
      t.rip = addr p.entry (if f.getLsbD 11 then 62 else 29) ∧
      Control a t ∧ t.regs.rcx = streamPtr a ∧ t.regs.rax = f ∧
      ∀ i < p.extent, current a t i = (recordCode (origin a) (errorCode a)).apply (original a) i := by
  obtain ⟨s,ran,pc,ctl,pt,w,view⟩ := record e
  obtain ⟨t,br,next,ct,pt',wf,same⟩ := testReset e ctl pc pt _ w
  exact ⟨t,steps_append ran br,next,ct,pt',wf,same.symm ▸ view⟩

theorem mark (e : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 29)
    (pointer : s.regs.rcx = streamPtr a) (f : Address) (wf : s.regs.rax = f) :
    let p := buffers a
    ∃ t, Steps p.entry ([(⟨addr p.entry 29,6,[]⟩ : Event)] ++ [(⟨addr p.entry 35,6,[]⟩ : Event),(⟨addr p.entry 41,2,[]⟩ : Event)] ++
        (if f.getLsbD 8 then [] else [(⟨addr p.entry 43,6,[]⟩ : Event)]) ++ [(⟨addr p.entry 49,4,[]⟩ : Event)]) s t ∧
      t.rip = addr (buffers a).entry 53 ∧ Control a t ∧ t.regs.rcx = streamPtr a ∧
      t.regs.rax = resetFlags f ∧ current a t = current a s := by
  obtain ⟨u,base,pc1,c1,p1,f1,m1⟩ := markReset e ctl pc pointer f wf
  obtain ⟨v,br,pc2,c2,p2,f2,m2⟩ := testReceiver e c1 pc1 p1 _ f1
  rw [baseBit] at pc2
  cases bit : f.getLsbD 8
  · rw [bit] at pc2
    obtain ⟨w,stop,pc3,c3,p3,f3,m3⟩ := markStop e c2 pc2 p2 _ f2
    obtain ⟨t,last,pc4,c4,p4,f4,m4⟩ := clearPending e c3 pc3 p3 _ f3
    have eq := resetMask f
    rw [bit] at eq
    refine ⟨t,steps_append (steps_append (steps_append base br) stop) last,pc4,c4,p4,?_,
      m4.trans (m3.trans (m2.trans m1))⟩
    rw [← eq]; exact f4
  · rw [bit] at pc2
    obtain ⟨t,last,pc3,c3,p3,f3,m3⟩ := clearPending e c2 pc2 p2 _ f2
    have eq := resetMask f
    rw [bit] at eq
    refine ⟨t,steps_append (steps_append (steps_append base br) (.stop v)) last,pc3,c3,p3,?_,
      m3.trans (m2.trans m1)⟩
    rw [← eq]; exact f3

theorem prepare (e : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 29)
    (pointer : s.regs.rcx = streamPtr a) (wf : s.regs.rax = flags (original a) (origin a))
    (view : ∀ i < (buffers a).extent,
      current a s i = (recordCode (origin a) (errorCode a)).apply (original a) i) :
    let p := buffers a
    ∃ t, Steps p.entry (updateTrace p (origin a) ((flags (original a) (origin a)).getLsbD 8)) s t ∧
      t.rip = addr (buffers a).entry 57 ∧ Control a t ∧
      ∀ i < p.extent, current a t i = updated (original a) (origin a) (errorCode a) i := by
  obtain ⟨u,ran,next,ct,ptr,flag,same⟩ := mark e ctl pc pointer _ wf
  obtain ⟨t,wrote,atCall,ct',_,stored⟩ := saveFlags e ct next ptr _ flag
  refine ⟨t,steps_append ran wrote,atCall,ct',?_⟩
  rw [stored,same]
  exact StreamDrop.apply_view view (recordFlags _ _)

end Quic.StreamResetLocal.X86_64
