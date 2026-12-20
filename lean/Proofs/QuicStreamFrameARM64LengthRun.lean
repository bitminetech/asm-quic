import Proofs.QuicVput2ARM64Baseline
import Proofs.QuicStreamFrameLengthEffect
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64LengthAdmit

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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
variable {ring : Load os.profile}

open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Arm64
variable {fit : representable a.b.q}

structure LengthBack {os : OS} (a : Invocation os) (fit : representable a.b.q) (s t : Arm64.State) : Prop where
  framed : Framed a t
  result : LengthEffect os.profile a.b fit (bytes s.mem) (bytes t.mem)
  pc : t.pc = continuation (a.calls (lengthSite os.profile))
  live : t.status = .Running
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j

theorem AtLength.invoke (h : AtLength a fit s) (e : Loaded l a) (z : LengthImage a)
    (ring : Load os.profile) (rest : Children Arm64.State) :
    let key := lengthKey os.profile a.b a.calls
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a (lengthChildren a rest)))
      [.nested .length (.inr (.inr (.inl key)))] s t ∧ LengthBack a fit s t := by
  intro key
  have grant := h.granted e z
  let d := a.calls (lengthSite os.profile)
  have target : d.actualEntry = a.b.child .length := lengthTarget e.located
  have entry : Vput2.ARM64.ScopedEntry d.actualEntry s := by cases os <;> exact grant.machine
  rw [target] at entry
  let t := Vput2.ARM64.execute (a.b.child .length) s
  have evidence : LengthObserved os d s key ∧ Vput2.Contract.Footprint os.profile key := by
    cases os
    · have checked := Vput2.ARM64.linux_equal
      have eq : Vput2.ARM64.publicKey .linux d s = key := by
        simp only [Vput2.ARM64.publicKey,target,h.arg,h.out,h.sp]
        rfl
      refine ⟨⟨eq,checked.publicControlAndAddresses.1 d s grant⟩,?_⟩
      · rw [← eq];exact checked.memoryBounds.2 d s grant
    · have checked := Vput2.ARM64.windows_equal
      have eq : Vput2.ARM64.publicKey .windows d s = key := by
        simp only [Vput2.ARM64.publicKey,target,h.arg,h.out,h.sp]
        rfl
      refine ⟨⟨eq,checked.publicControlAndAddresses.1 d s grant⟩,?_⟩
      · rw [← eq];exact checked.memoryBounds.2 d s grant
    · have checked := Vput2.ARM64.macos_equal
      have eq : Vput2.ARM64.publicKey .macos d s = key := by
        simp only [Vput2.ARM64.publicKey,target,h.arg,h.out,h.sp]
        rfl
      refine ⟨⟨eq,checked.publicControlAndAddresses.1 d s grant⟩,?_⟩
      · rw [← eq];exact checked.memoryBounds.2 d s grant
  refine ⟨t,.call .length (lengthPresent _) (congrArg some h.pc) rfl
    ⟨grant,evidence.1,evidence.2,rfl⟩ (fun _ eq => eq),?_⟩
  have checked := Vput2.ARM64.linux_equal
  have result := checked.referenceOutput _ _ (UInt64.ofBitVec (lengthValue a.b.q fit))
    (lengthBound _ fit) entry (h.input e)
  have g := e.geometry
  change Vput2.ARM64.resultBytes t (s.readReg64 .x1) = lengthBytes a.b.q fit at result
  have frame := (checked.memoryBounds.1 _ _ entry).2.1
  have exactState : t = Vput2.ARM64.expectedState s :=
    (checked.confidentialityClassification.2 _ _ entry).1
  rw [h.out] at frame result
  have same : MemoryFrame (lengthArea os.profile a.b).Contains s.mem t.mem := by
    refine ⟨fun v hv => frame v (lengthMiss g v hv).1 (lengthMiss g v hv).2,?_,?_⟩
    · intro v
      rw [exactState]
      exact (Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _).trans
        (Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _)
    · intro v n ok
      rw [exactState]
      apply Quic.RangesRemove.ARM64.readable_write8
      exact Quic.RangesRemove.ARM64.readable_write8 _ _ _ _ _ ok
  have out : LengthEffect os.profile a.b fit (bytes s.mem) (bytes t.mem) := by
    refine ⟨?_,fun v hv => by rw [byteAtAddress,byteAtAddress,frame v (lengthMiss g v hv).1 (lengthMiss g v hv).2]⟩
    rw [LengthPair,byteAtAddress,byteAtAddress]
    have conv (b : BitVec 8) : UInt8.ofNat b.toNat = UInt8.ofBitVec b := by
      apply UInt8.toBitVec_inj.mp
      simp
    simpa only [Vput2.ARM64.resultBytes,conv] using result
  have f : Framed a t := h.frame.extend (MemoryFrame.weaken same
    (fun _ hit => .inr (.inr (.inr (submem (lengthOutput g) hit)))))
  obtain ⟨_,pc,sp,live,regs⟩ := checked.callingConvention.2.1 _ _ entry
  refine ⟨f,out,pc.trans h.link,live,sp,by rw [exactState];rfl,?_⟩
  intro j hj
  apply regs <;> bv_omega

end Quic.StreamFrame.ARM64
