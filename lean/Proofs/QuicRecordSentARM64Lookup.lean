import Proofs.QuicRecordSentARM64Locator

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


abbrev Preserved (i : BitVec 5) := i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4

theorem locatorReturn (e : Loaded load a) {m : Bytes} (h : Held a m s)
    (sp : t.sp = s.sp) (live : t.status = .Running)
    (keep : ∀ i, Preserved i → t.regs.read i = s.regs.read i)
    (ambient : Quic.RecordAt.ARM64.ambient t = Quic.RecordAt.ARM64.ambient s)
    {w} (mem : t.mem = s.mem.write64 (a.b.locator os.profile) w) :

    Control a m t ∧ wordAt (bytes t.mem) (a.b.locator os.profile) = w := by
  have frame := Framed.word e h.frame (.inr e.geometry.locator.1) mem
  have store := (congrArg bytes mem).trans (store8_bytes _ _ _ e.geometry.resultValid)
  obtain ⟨view,spill,result⟩ := locatorEffects e h.view h.spill store

  refine ⟨⟨frame,view,spill,live,(congrArg State.vregs ambient).trans h.vector,
    (congrArg State.tpidrEl0 ambient).trans h.thread,(congrArg State.fpsr ambient).trans h.fpsr,
    ?_,sp.trans h.sp,?_,?_,?_⟩,result⟩
  · obtain ⟨r18,r25,r26,r27,r28,r31⟩ := h.reserved
    exact ⟨(keep 18 (by decide)).trans r18,(keep 25 (by decide)).trans r25,
      (keep 26 (by decide)).trans r26,(keep 27 (by decide)).trans r27,
      (keep 28 (by decide)).trans r28,(keep 31 (by decide)).trans r31⟩
  · exact (keep 19 (by decide)).trans h.state
  · exact (keep 20 (by decide)).trans h.request
  · exact (keep 21 (by decide)).trans h.conn

end Quic.RecordSent.ARM64
