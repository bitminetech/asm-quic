import Proofs.QuicCryptoUnackedRISCV64Equal
import Proofs.QuicOnLossTimerRISCV64SpaceChild
import Expected.QuicOnLossTimerRISCV64UnackedEnv
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerUnackedInside
import Proofs.QuicOnLossTimerRISCV64UnackedStart

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space)
variable {q : Space} {r : SentRing}


open Quic.StreamFree.Registered (subinside)
open Quic.CryptoUnacked (callerBytes)

theorem UnackedStart.grant (h : UnackedStart a q s) (e : Loaded load a) (z : UnackedEnv a)
    (input : SentInput a.b (original a) q r) :
    CryptoUnacked.RISCV64.Loaded (a.calls 8) (unackedGuest a z q r s) := by
  have g := e.geometry
  have link := (e.bound.unacked_link g (h.image e)).1
  have area := e.bound.unacked_geometry g (h.image e) r q CryptoUnacked.rvImage.length z.valid z.stack z.separate
  have well := input.well g
  have inp := h.inputs e input
  have pc := h.pc.trans (congrArg some e.bound.unacked.symm)
  have result : canWrite a.b (a.b.work .linuxRV + 16) 8 :=
    ⟨by decide,g.pnInput.aligned,.inr g.pnInput.write⟩
  have f := h.framed.1.platform
  obtain ⟨misa,senv,menv,user,_⟩ := e.live s f
  obtain ⟨status,_,hs,hm,_⟩ := e.translation s f.regs
  have done_ : (CryptoUnacked.returnPC (a.calls 8)).toNat % 2 = 0 := by
    rw [e.bound.afterCall]
    change (a.b.entry + 326).toNat % 2 = 0
    have base := e.aligned
    rw [BitVec.toNat_add,show (326 : Address).toNat = 326 by rfl]
    omega
  refine ⟨link,area,uBorrowed _ _ _,well,inp,pc,h.link.trans (congrArg some e.bound.afterCall.symm),
    ?_,h.conn,h.arg,h.out,user,⟨status,hs,hm⟩,?_,misa,senv,menv,?_,g.child_aligned,done_,
    fun _ _ => trivial,?_,?_,z.write s f,?_,?_,?_⟩
  · change s.regs.get? .x2 = some (a.b.fp .linuxRV - 0)
    rw [h.sp];congr 1;bv_omega
  · intro t agree
    obtain ⟨_,mode,_,_,trans⟩ := e.translation t fun i closed =>
      (f.regs i closed).trans (agree i fun hit => closed (.inl (.inl hit)))
    exact ⟨mode,trans⟩
  · rw [e.bound.unacked];exact z.aligned
  · rw [e.bound.unacked];exact z.fetch s f
  · intro t frame v n size where_
    obtain ⟨mask,read⟩ := z.read s f t frame v n size where_
    exact ⟨mask,read⟩
  · exact e.writeLinear _ _ result
  · intro i hi
    have reserve := z.reserve i hi
    rw [e.writeLinear _ _ result i hi] at reserve
    exact reserve
  · intro v i hi eq
    exact (e.writeInjective _ v _ result i hi
      ((e.writeLinear _ _ result i hi).trans eq.symm)).symm

end Quic.OnLossTimer.RISCV64
