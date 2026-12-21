import Proofs.QuicOnAckARM64AtSample

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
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
    RTTSample.ARM64.LoadedEntry (sampleOS os) (sampleLoad (a.calls (Call.sample.index os.profile))) s := by
  have g := e.geometry
  have src : inside (a.b.scratch os.profile) (latestPtr os.profile a.b) 8 :=
    g.frameWord (off := latestSlot os.profile) (by cases os <;> decide) (by decide)
  have del : inside (a.b.scratch os.profile) (delayPtr os.profile a.b) 8 :=
    g.frameWord (off := latestSlot os.profile+8) (by cases os <;> decide) (by decide)
  have align : (childSP os.profile a.b).toNat % 16 = 0 :=
    g.nested_aligned.trans (by cases os <;> rfl)
  have conn : RTTSample.ARM64.conn s = a.b.connection := h.args.conn
  have latest : RTTSample.ARM64.latestPtr s = latestPtr os.profile a.b := h.args.latest
  have delay : RTTSample.ARM64.delayPtr s = delayPtr os.profile a.b := h.args.delay
  have now : RTTSample.ARM64.nowPtr s = a.b.clock := h.args.now
  refine ⟨?_,?_,?_⟩
  · rw [sampleTarget e]
    refine ⟨h.child z,h.pc,h.live,?_,?_,z.valid,?_,?_,?_,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [h.sp];exact align
    · change (reg s 30).toNat % 4 = 0
      rw [h.link];exact ((h.frame.text e).wrapper ⟨154,by decide⟩).1
    · rw [conn];exact g.sampleState
    · rw [latest];exact g.sampleLatest
    · rw [delay];exact g.sampleDelay
    · rw [now];exact g.sampleClock
    · rw [conn];exact g.sampleApart z.valid (fun _ hv => (z.fixed _ hv).1)
    · rw [conn,latest];exact g.sampleStack src
    · rw [conn,delay];exact g.sampleStack del
    · rw [conn,now];exact g.clockApart
    · rw [latest];exact h.frame.read e _ _ (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) src))))
    · rw [delay];exact h.frame.read e _ _ (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) del))))
    · rw [now];exact h.frame.read e _ _ (.inl g.clockAccess)
    · rw [conn];exact h.frame.read e _ _ (.inl (g.connHit (d := 2288) (by decide) (by decide)))
    · rw [conn];exact h.frame.read e _ _ (.inl (g.connHit (d := 2264) (by decide) (by decide)))
    · rw [conn];exact h.frame.read e _ _ (.inl (g.connHit (d := 72) (by decide) (by decide)))
    · rw [conn];exact h.frame.read e _ _ (.inl (g.connHit (d := 2096) (by decide) (by decide)))
    · rw [conn];exact h.frame.read e _ _ (.inl (g.connHit (d := 2272) (by decide) (by decide)))
    · rw [conn];exact h.frame.read e _ _ (.inl (g.connHit (d := 2280) (by decide) (by decide)))
    · rw [conn];exact h.frame.write e _ _ (.inl (g.connHit (d := 2256) (by decide) (by decide)))
    · rw [conn];exact h.frame.write e _ _ (.inl (g.connHit (d := 2288) (by decide) (by decide)))
    · rw [conn];exact h.frame.write e _ _ (.inl (g.connHit (d := 2264) (by decide) (by decide)))
    · rw [conn];exact h.frame.write e _ _ (.inl (g.connHit (d := 2272) (by decide) (by decide)))
    · rw [conn];exact h.frame.write e _ _ (.inl (g.connHit (d := 2280) (by decide) (by decide)))
  · rw [conn]
    have link := h.linked e
    cases os <;> exact link
  · have done := h.link.trans (resume_eq e .sample)
    cases os <;> exact done

end Quic.OnAck.ARM64
