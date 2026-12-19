import Proofs.QuicCryptoUnackedX86Equal
import Proofs.QuicOnLossTimerX86SpaceChild
import Expected.QuicOnLossTimerX86UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerUnackedInside
import Proofs.QuicOnLossTimerX86UnackedStart

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}


open Quic.StreamFree.Registered (subinside)
open Quic.CryptoUnacked (callerBytes)

theorem UnackedStart.grant (h : UnackedStart a q s) (e : Loaded load a) (z : UnackedEnv a)
    (input : SentInput a.b (original a) q r) :
    CryptoUnacked.X86_64.Loaded (unackedOS os) (unackedLoad a) (unackedGuest a q r s) := by
  have g := e.geometry
  have link := (e.bound.unacked_link g (h.image e)).1
  have area := e.bound.unacked_geometry g (h.image e) r q CryptoUnacked.x86Image.length z.valid z.stack z.separate
  have well := input.well g
  have inp := h.inputs e input
  have pc := h.pc.trans (e.bound.unacked.symm)
  have code := h.child e z
  rw [← e.bound.unacked] at code
  have sp : s.regs.rsp = a.b.childSP os.profile := by
    exact h.sp
  have atStack : s.regs.rsp.toNat % 16 = 8 := by
    rw [sp,g.child_aligned]
    cases os <;> rfl
  have caller := e.bound.unacked_inside g
  have ret := h.link.trans e.bound.afterCall.symm
  have geo : CryptoUnacked.Geometry os.profile CryptoUnacked.x86Image.length (callerBytes os.profile).length
      (CryptoUnacked.publicKey (a.calls 8) s.regs.rsp (r.layout a.b os.profile q) r.slots) := by
    rw [sp];exact area
  let k := CryptoUnacked.publicKey (a.calls 8) s.regs.rsp (r.layout a.b os.profile q) r.slots
  have data : ∀ v, (k.layout.stateRegion.Contains v ∨ k.layout.requestRegion.Contains v ∨
      k.layout.resultRegion.Contains v ∨ (CryptoUnacked.stackRegion os.profile k).Contains v) →
      canonical v = true := by
    intro v hit
    apply (e.readable v _).2
    rcases hit with state|req|res|st
    · exact .inr (.inl state)
    · exact .inr (.inr (submem g.work16 req))
    · exact .inr (.inr (submem g.pnInput.read res))
    · unfold k at st
      rw [sp] at st
      exact .inr (.inr (submem (g.uStackFits (a.calls 8) r q) st))
  have text : ∀ v, (Region.mk (a.calls 8).actualEntry CryptoUnacked.x86Image.length).Contains v ∨
      (callerRegion (a.calls 8)).Contains v → canonical v = true := by
    intro v which
    rcases which with a1|a2
    · rw [e.bound.unacked] at a1
      exact (z.executable v a1).2
    · exact (e.executable v (submem caller a2)).2
  have can := (e.executable _ (g.resumeInside 8)).2
  rw [← e.bound.afterCall] at can
  cases os <;> exact ⟨link,geo,uBorrowed _ _ _,well,inp,h.conn,h.arg,h.out,pc,h.running,
    code,atStack,ret,data,text,can⟩

end Quic.OnLossTimer.X86_64
