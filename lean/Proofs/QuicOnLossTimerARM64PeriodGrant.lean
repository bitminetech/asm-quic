import Proofs.QuicOnLossTimerARM64PeriodStart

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

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)

theorem aligned5 (e : Loaded load a) :
    (a.b.resume os.profile 5).toNat % 4 = 0 := by
  rw [Buffers.resume,e.located.entry,load.entryIdentity,e.incoming.1]
  have slide := load.pageSlide
  have base : (linkMap os.profile).entry.toNat % 4 = 0 := by cases os <;> decide
  have off : (callOffset os.profile 5 + os.profile.callLength) % 4 = 0 := by
    cases os <;> decide
  have align : load.slide.toNat % 4 = 0 := by
    split at slide <;> omega
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem PeriodStart.grant (h : PeriodStart a x s) (e : Loaded load a) (z : PeriodEnv a) :
    ∃ q : PTOPeriodUncapped.Registered.Load (periodOS os).profile,
      q.base = a.b.child .period ∧ q.returnPC = a.b.resume os.profile 5 ∧
      (PTOPeriodUncapped.ARM64.model (periodOS os)).entry q s := by
  have g := e.geometry
  have linked := e.bound.period_linked g (h.image e)
  rw [period_profile] at linked
  obtain ⟨q,base,ret,call⟩ := linked
  refine ⟨q,base,ret,?_⟩

  change PTOPeriodUncapped.ARM64.Entry q.base s ∧
    PTOPeriodUncapped.ARM64.ptr s 30 = q.returnPC ∧
    PTOPeriodUncapped.Registered.LoadedCall q s.mem.read8 (PTOPeriodUncapped.ARM64.ptr s 2)
  rw [base,ret,h.out]
  refine ⟨?_,h.link,call⟩
  constructor
  · exact h.child e z
  · exact h.pc
  · exact h.running
  · rw [h.sp];exact g.fp_aligned
  · rw [h.link];exact aligned5 e
  · rw [h.conn];exact g.connExtent
  · rw [h.arg];exact ⟨g.work.aligned,g.work.fit⟩
  · rw [h.out];exact ⟨g.workNext.aligned,g.workNext.fit⟩
  · rw [h.conn,h.arg];exact g.connStack g.work
  · rw [h.conn,h.out];exact g.connStack g.workNext
  · rw [h.arg,h.out];exact g.work_apart
  · rw [h.out];exact g.code_apart z.valid z.stack
  · rw [h.arg];exact h.framed.read e _ _ (.inr (.inr g.work.read))
  · rw [h.conn];exact h.framed.read e _ _ (.inr (.inl (g.periodWord (o := varianceOffset) (by decide))))
  · rw [h.conn];exact h.framed.read e _ _ (.inr (.inl (g.periodWord (o := smoothOffset) (by decide))))
  · rw [h.conn];exact h.framed.read e _ _ (.inr (.inl (g.periodWord (o := delayOffset) (by decide))))
  · rw [h.conn];exact h.framed.read e _ _ (.inr (.inl (g.periodWord (o := countOffset) (by decide))))

  · rw [h.out];exact h.framed.write e _ _ (.inr g.workNext.write)

end Quic.OnLossTimer.ARM64
