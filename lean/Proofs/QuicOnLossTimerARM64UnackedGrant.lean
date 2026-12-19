import Proofs.QuicCryptoUnackedARM64Equal
import Proofs.QuicOnLossTimerARM64SpaceChild
import Expected.QuicOnLossTimerARM64UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerUnackedInside
import Proofs.QuicOnLossTimerARM64UnackedStart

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

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}


open Quic.StreamFree.Registered (subinside)
open Quic.CryptoUnacked (callerBytes)

theorem aligned8 (e : Loaded load a) :
    (a.b.resume os.profile 8).toNat % 4 = 0 := by
  rw [Buffers.resume,e.located.entry,load.entryIdentity,e.incoming.1]
  have slide := load.pageSlide
  have base : (linkMap os.profile).entry.toNat % 4 = 0 := by cases os <;> decide
  have off : (callOffset os.profile 8 + os.profile.callLength) % 4 = 0 := by
    cases os <;> decide
  have align : load.slide.toNat % 4 = 0 := by
    split at slide <;> omega
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem UnackedStart.grant (h : UnackedStart a q s) (e : Loaded load a) (z : UnackedEnv a)
    (input : SentInput a.b (original a) q r) :
    CryptoUnacked.ARM64.Loaded (unackedOS os) (unackedLoad a) (unackedGuest a q r s) := by
  have g := e.geometry
  have link := (e.bound.unacked_link g (h.image e)).1
  have area := e.bound.unacked_geometry g (h.image e) r q CryptoUnacked.armImage.length z.valid z.stack z.separate
  have well := input.well g
  have inp := h.inputs e input
  have pc := h.pc.trans (e.bound.unacked.symm)
  have code := h.child e z
  rw [← e.bound.unacked] at code
  have sp : s.sp = a.b.childSP os.profile := by
    rw [h.sp,Buffers.childSP,show BitVec.ofNat 64 os.profile.stack = 0 by cases os <;> rfl];bv_omega
  have atStack : s.sp.toNat % 16 = 0 := by
    rw [sp,g.child_aligned]
    cases os <;> rfl
  have caller := e.bound.unacked_inside g
  have ret := h.link.trans e.bound.afterCall.symm
  have geo : CryptoUnacked.Geometry os.profile CryptoUnacked.armImage.length (callerBytes os.profile).length
      (CryptoUnacked.publicKey (a.calls 8) s.sp (r.layout a.b os.profile q) r.slots) := by
    rw [sp];exact area
  have read : ∀ v n, (CryptoUnacked.fits a.b.arena v n ∨
      CryptoUnacked.fits ⟨a.b.work os.profile,16⟩ v n) → s.mem.canRead v n = true := by
    intro v n which
    apply h.framed.read e
    exact .inr (which.imp_right fun t => subinside g.work16 t)
  have write := h.framed.write e _ _ (.inr g.pnInput.write)
  have exec : s.mem.canExec (a.calls 8).actualCall (callerBytes os.profile).length = true :=
    (MemoryFrame.executable h.framed _ _).trans (e.executable _ _ caller)
  have align := aligned8 e
  rw [← e.bound.afterCall] at align
  cases os <;> exact ⟨link,geo,uBorrowed _ _ _,well,inp,h.conn,h.arg,h.out,pc,h.running,
    code,read,write,atStack,ret,exec,align⟩

end Quic.OnLossTimer.ARM64
