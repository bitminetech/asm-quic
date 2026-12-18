import Proofs.QuicRecordSentX86Locator

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem locatorReturn (e : Loaded load a) {m : Bytes} (h : Held a m s)
    (sp : t.regs.rsp = frameBase a.b) (live : t.ms = none)
    (keep : Quic.RecordAt.X86_64.nonvolatile t = Quic.RecordAt.X86_64.nonvolatile s)
    (ambient : Quic.RecordAt.X86_64.ambient t = Quic.RecordAt.X86_64.ambient s)
    {w} (mem : t.mem = s.mem.writeSize .q (a.b.locator os.profile) w) :

    Control a m t ∧ wordAt (bytes t.mem) (a.b.locator os.profile) = w := by
  have frame := Framed.word e h.frame (.inr e.geometry.locator.1) mem
  have store := (congrArg bytes mem).trans (store8_bytes _ _ _ e.geometry.resultValid)
  obtain ⟨view,spill,result⟩ := locatorEffects e h.view h.spill store

  simp only [Quic.RecordAt.X86_64.nonvolatile,Quic.RecordAt.X86_64.ambient,Prod.mk.injEq] at keep ambient
  obtain ⟨rbx,rbp,r12,_,r14,r15⟩ := keep
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := ambient
  refine ⟨⟨frame,view,spill,live,Eq.trans ?_ h.ambient,
    ⟨r14.trans h.reserved.1,r15.trans h.reserved.2⟩,sp,rbx.trans h.state,
    rbp.trans h.request,r12.trans h.conn⟩,result⟩
  rw [Quic.HeapFree.X86_64.ambient,Quic.HeapFree.X86_64.ambient,fs,gs,xmm,mx,mmx,df]

end Quic.RecordSent.X86_64
