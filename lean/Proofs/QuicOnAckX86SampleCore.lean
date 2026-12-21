import Proofs.QuicOnAckX86AtSample

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}


theorem sampleTarget (e : Loaded l a) :
    (sampleLoad (a.calls (Call.sample.index os.profile))).actualEntry = a.b.child .rtt := by
  have h := Call.sample.target e.located
  cases os <;> exact h.symm

theorem AtSample.entry (h : AtSample a m slots v w s) (e : Loaded l a) (z : SampleImage a) :
    RTTSample.X86_64.LoadedEntry (sampleOS os) (sampleLoad (a.calls (Call.sample.index os.profile))) s := by
  have g := e.geometry
  have src : inside (a.b.scratch os.profile) (latestPtr os.profile a.b) 8 :=
    g.frameWord (off := latestSlot os.profile) (by cases os <;> decide) (by decide)
  have del : inside (a.b.scratch os.profile) (delayPtr os.profile a.b) 8 :=
    g.frameWord (off := latestSlot os.profile+8) (by cases os <;> decide) (by decide)
  have align : (childSP os.profile a.b).toNat % 16 = 8 :=
    g.nested_aligned.trans (by cases os <;> rfl)
  have conn : RTTSample.X86_64.conn s = a.b.connection := h.args.conn
  have latest : RTTSample.X86_64.latestPtr s = latestPtr os.profile a.b := h.args.latest
  have delay : RTTSample.X86_64.delayPtr s = delayPtr os.profile a.b := h.args.delay
  have now : RTTSample.X86_64.nowPtr s = a.b.clock := h.args.now
  refine ⟨?_,?_,?_⟩
  · rw [sampleTarget e]
    have ret := returnHit e
    have canonicalRead {addr : Address} (hit : inside (a.b.scratch os.profile) addr 8) :
        ∀ i < 8, canonical (RTTSample.relativeAddress addr i) = true :=
      fun _ hi => (e.readable _ (.inr (.inr (.inr (offset_in g.stack
        (subinside (Geometry.scratchStack _ _) hit) hi))))).2
    refine ⟨h.child z,h.pc,h.live,?_,z.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,?_,?_,?_,h.direction⟩
    · rw [h.sp];exact align
    · rw [conn];exact g.sampleState
    · rw [latest];exact g.sampleLatest
    · rw [delay];exact g.sampleDelay
    · rw [now];exact g.sampleClock
    · rw [h.sp];exact ⟨by omega,subvalid g.scratch ret⟩
    · rw [conn];exact g.sampleApart z.valid (fun _ hv => (z.fixed _ hv).1)
    · rw [conn,latest];exact g.sampleStack src
    · rw [conn,delay];exact g.sampleStack del
    · rw [conn,now];exact g.clockApart
    · rw [conn,h.sp];exact g.sampleStack ret
    · exact fun _ hi => (z.executable _ (offset_in z.valid
        (show inside (sampleText a.b) (a.b.child .rtt) 239 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)).2
    · rw [conn];exact fun _ hi => (e.readable _ (.inl (offset_in g.state g.connRegion hi))).2
    · rw [latest];exact canonicalRead src
    · rw [delay];exact canonicalRead del
    · rw [now];exact fun _ hi => (e.readable _ (.inl (offset_in g.state g.clockAccess hi))).2
    · rw [h.sp];exact canonicalRead ret
    · rw [h.link]
      exact (e.executable _ (g.site (d := 651) (by rw [size os];decide))).2
  · rw [conn]
    have link := h.linked e
    cases os <;> exact link
  · have done := h.link.trans (resume_eq e .sample)
    cases os <;> exact done

end Quic.OnAck.X86_64
