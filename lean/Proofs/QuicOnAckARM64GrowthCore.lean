import Proofs.QuicOnAckARM64GrowthSpan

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

variable {slots : List (Nat × Address)} {row : Receipt}


theorem AtGrowth.entry (h : AtGrowth a m slots row s) (e : Loaded l a) (z : GrowthImage a) :
    CCAckedRFC.ARM64.LoadedEntry (growthOS os) (growthLoad (a.calls (Call.grow.index os.profile))) s := by
  have g := e.geometry
  have src : inside (a.b.scratch os.profile) (sentPtr os.profile a.b) 8 :=
    g.frameWord (off := detectArgOffset os.profile) (by cases os <;> decide) (by decide)
  have sz : inside (a.b.scratch os.profile) (sizePtr os.profile a.b) 8 :=
    g.frameWord (off := detectArgOffset os.profile+8) (by cases os <;> decide) (by decide)
  have flag : inside (a.b.scratch os.profile) (underusedPtr os.profile a.b) 8 :=
    g.frameWord (off := underusedSlot os.profile) (by cases os <;> decide) (by decide)
  have align : (childSP os.profile a.b).toNat % 16 = 0 :=
    g.nested_aligned.trans (by cases os <;> rfl)
  have conn : CCAcked.ARM64.cc s = growthPtr a.b := h.args.conn
  have under : CCAckedRFC.ARM64.underusedPtr s = underusedPtr os.profile a.b := h.args.flag
  have first := subvalid z.valid z.gateSpan
  have second := subvalid z.valid z.bodySpan
  have gateApart := g.growthApart first (fun _ hv => (z.fixed _ (submem z.gateSpan hv)).1)
  have bodyApart := g.growthApart second (fun _ hv => (z.fixed _ (submem z.bodySpan hv)).1)
  have stackRead {addr : Address} (hit : inside (a.b.scratch os.profile) addr 8) :
      s.mem.canRead addr 8 = true :=
    h.frame.read e _ _ (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) hit))))
  have field {d : Nat} (fit : d+8 ≤ 24) :
      inside a.b.state (growthPtr a.b + BitVec.ofNat 64 d) 8 :=
    subinside g.growthHit (inside_offset g.growthState.2 fit (by decide))
  refine ⟨?_,?_,?_⟩
  · rw [growthTarget e]
    refine ⟨h.pc,h.gate z,z.valid,?_,?_,?_,?_,?_⟩
    · rw [conn];exact gateApart
    · rw [under];exact g.growthUnderused
    · rw [conn,under];exact g.growthStack flag
    · rw [under];exact stackRead flag
    let t := s.setPC (CCAckedRFC.ARM64.bodyBase (a.b.child .growth))
    change CCAcked.ARM64.Entry _ t
    have cc : CCAcked.ARM64.cc t = growthPtr a.b := h.args.conn
    have send : CCAcked.ARM64.sentPtr t = sentPtr os.profile a.b := h.args.sent
    have amount : CCAcked.ARM64.sizePtr t = sizePtr os.profile a.b := h.args.size
    refine ⟨h.body z,rfl,h.live,?_,?_,second,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change s.sp.toNat % 16 = 0
      rw [h.sp];exact align
    · change (reg s 30).toNat % 4 = 0
      rw [h.link];exact ((h.frame.text e).wrapper ⟨186,by decide⟩).1
    · rw [cc];exact g.growthState
    · rw [send];exact g.growthSent
    · rw [amount];exact g.growthSize
    · rw [cc];exact bodyApart
    · rw [cc,send];exact g.growthStack src
    · rw [cc,amount];exact g.growthStack sz
    · rw [send];exact stackRead src
    · rw [amount];exact stackRead sz
    · rw [cc];exact h.frame.read e _ _ (.inl (field (d := 16) (by decide)))
    · rw [cc];exact h.frame.read e _ _ (.inl (field (d := 0) (by decide)))
    · rw [cc];exact h.frame.read e _ _ (.inl (field (d := 8) (by decide)))
    · rw [cc];exact h.frame.write e _ _ (.inl (field (d := 0) (by decide)))
  · change CCAckedRFC.Registered.LinkedCall (growthOS os).profile (growthLoad (a.calls (Call.grow.index os.profile))) s.mem.read8 (CCAcked.ARM64.cc s)
    rw [conn]
    have link := h.linked e
    cases os <;> exact link
  · have done := h.link.trans (resume_eq e .grow)
    cases os <;> exact done

end Quic.OnAck.ARM64
