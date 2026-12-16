import Proofs.QuicWinsockX86Control

namespace Quic.Winsock.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {k : Service} {p : Key} {s t u : Cpu} {es : List Event}


theorem fdValue (e : Loaded .reset l p s) (fr : Frame .reset p s.mem t.mem) :
    t.mem.readSize .q p.input = s.mem.readSize .q p.input := by
  have g := e.geometry.arguments rfl
  exact MemoryFrame.read64 fr _ (fun _ hi => g.2.2.2.2.2 _ (offset_in g.1
    (show inside p.inSlot p.input 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi))

theorem resetReady (e : Loaded .reset l p s) : Native .reset p (resetEntry s) := by
  let f := p.frame .x86 .reset
  have sp : s.regs.rsp-88 = f := by rw [e.sp];rfl
  have g := e.geometry
  obtain ⟨a,b,c,d,h,_⟩ := stackReads s.mem f (plus p.entry 82)
  refine ⟨e.live,e.df,congrArg (· - 8) sp,alignedFrame g,?_,?_,
    congrArg (· + 72) sp,rfl,?_,?_,?_,?_,?_,g.room 32 48 (by decide) (by decide)⟩
  · rw [resetData e];unfold stackData;exact Quic.DerIntGet.X86_64.readWordWrite _ _ _
  · simpa [plus] using g.room 0 32 (by decide) (by decide)
  · rw [resetData e];exact a
  · rw [resetData e];exact b
  · rw [resetData e];exact c
  · rw [resetData e];exact d
  · rw [resetData e];exact h

theorem resetArgs (e : Loaded .reset l p s) :
    args .reset (resetEntry s) = request .reset (s.mem.readSize .q p.input) := by
  have fd : (resetEntry s).regs.rcx = s.mem.readSize .q p.input := by
    let t := reset1 (reset0 s)
    change t.mem.readSize .q s.regs.rdi = _
    rw [(e.inputs rfl).1]
    apply fdValue (t := t) e
    change Frame .reset p s.mem (s.mem.writeSize .d (s.regs.rsp-88+72) 0)
    rw [e.sp]
    exact clearFrame _ _ fun _ h => .inl (offset_in e.geometry.stackValid
      (e.geometry.room 72 4 (by decide) (by decide)) h)
  have inp : (resetEntry s).mem.readSize .d (resetEntry s).regs.r8 = 0 := by
    rw [(resetReady e).2.2.2.2.2.2.1,resetData e];exact (stackReads _ _ _).2.2.2.2.2
  unfold args request
  rw [fd,inp] <;> rfl

end Quic.Winsock.X86_64
