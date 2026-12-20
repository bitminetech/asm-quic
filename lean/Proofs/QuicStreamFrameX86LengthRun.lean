import Proofs.QuicVput2X86Baseline
import Proofs.QuicStreamFrameLengthEffect
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86LengthAdmit

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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
variable {ring : Load os.profile}

open Quic.StreamAdvance.X86_64 (MemoryFrame)
variable {fit : representable a.b.q}

structure LengthBack {os : OS} (a : Invocation os) (fit : representable a.b.q) (s t : Cpu) : Prop where
  framed : Framed a t
  result : LengthEffect os.profile a.b fit (bytes s.mem) (bytes t.mem)
  pc : t.rip = continuation (a.calls (lengthSite os.profile))
  live : t.ms = none
  sp : t.regs.rsp = a.b.fp os.profile
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  kept : t.regs = {s.regs with rax := 0,rcx := lengthValue a.b.q fit,rsp := s.regs.rsp + 8}

theorem AtLength.invoke (h : AtLength a fit s) (e : Loaded l a) (z : LengthImage a)
    (ring : Load os.profile) (rest : Children Cpu) :
    let key := lengthKey os.profile a.b a.calls
    ∃ t, Route engine os.profile a.b (gateChildren a ring (varintChildren a (lengthChildren a rest)))
      [.nested .length (.inr (.inr (.inl key)))] s t ∧ LengthBack a fit s t := by
  intro key
  have grant := h.granted e z
  let d := a.calls (lengthSite os.profile)
  have target : d.actualEntry = a.b.child .length := lengthTarget e.located
  have entry : Vput2.X86_64.ScopedEntry d.actualEntry s := by cases os <;> exact grant.machine
  rw [target] at entry
  let t := Vput2.X86_64.final (a.b.child .length) s
  have evidence : LengthObserved os d (lengthState a s) key ∧ Vput2.Contract.Footprint os.profile key ∧
      Vput2.X86_64.ambient t = Vput2.X86_64.ambient s := by
    cases os
    · have checked := Vput2.X86_64.linux_equal
      have eq : Vput2.X86_64.publicKey .linux d (lengthState a s) = key := by
        simp only [Vput2.X86_64.publicKey,lengthState,target,h.arg,h.out,h.sp]
        rfl
      refine ⟨⟨eq,checked.publicControlAndAddresses.1 d (lengthState a s) grant⟩,?_,?_⟩
      · rw [← eq];exact checked.memoryBounds.2 d (lengthState a s) grant
      · dsimp only [t]
        rw [← target];exact (checked.callingConvention.2.2 d (lengthState a s) grant).2
    · have checked := Vput2.X86_64.macos_equal
      have eq : Vput2.X86_64.publicKey .macos d (lengthState a s) = key := by
        simp only [Vput2.X86_64.publicKey,lengthState,target,h.arg,h.out,h.sp]
        rfl
      refine ⟨⟨eq,checked.publicControlAndAddresses.1 d (lengthState a s) grant⟩,?_,?_⟩
      · rw [← eq];exact checked.memoryBounds.2 d (lengthState a s) grant
      · dsimp only [t]
        rw [← target];exact (checked.callingConvention.2.2 d (lengthState a s) grant).2
    · have checked := Vput2.X86_64.windows_equal
      have eq : Vput2.X86_64.publicKey .windows d (lengthState a s) = key := by
        simp only [Vput2.X86_64.publicKey,lengthState,target,h.arg,h.out,h.sp]
        rfl
      refine ⟨⟨eq,checked.publicControlAndAddresses.1 d (lengthState a s) grant⟩,?_,?_⟩
      · rw [← eq];exact checked.memoryBounds.2 d (lengthState a s) grant
      · dsimp only [t]
        rw [← target];exact (checked.callingConvention.2.2 d (lengthState a s) grant).2
  refine ⟨t,.call .length (lengthPresent _) (congrArg some h.pc) rfl
    ⟨grant,evidence.1,evidence.2.1,rfl⟩ (fun _ eq => eq),?_⟩
  have checked := Vput2.X86_64.linux_equal
  have result := checked.referenceOutput _ _ (UInt64.ofBitVec (lengthValue a.b.q fit))
    (lengthBound _ fit) entry (h.input e)
  have g := e.geometry
  change t.mem = Vput2.X86_64.writeBytes s.mem s.regs.rsi ((lengthBytes a.b.q fit).map UInt8.toBitVec) at result
  have frame := checked.memoryBounds.1 _ _ entry
  rw [h.out] at frame result
  have same : MemoryFrame (lengthArea os.profile a.b).Contains s.mem t.mem := by
    exact fun v hv => frame v (lengthMiss g v hv).1 (lengthMiss g v hv).2
  have out : LengthEffect os.profile a.b fit (bytes s.mem) (bytes t.mem) := by
    refine ⟨?_,fun v hv => by rw [byteAtAddress,byteAtAddress,frame v (lengthMiss g v hv).1 (lengthMiss g v hv).2]⟩
    rw [LengthPair,byteAtAddress,byteAtAddress]
    have apart (p : Val) : p ≠ p + 1 := by bv_omega
    rw [result,lengthBytes_eq]
    simp [Vput2.X86_64.writeBytes,Mem.read_write_same,Mem.read_write_ne,apart]
  have f : Framed a t := h.frame.extend (MemoryFrame.weaken same
    (fun _ hit => .inr (.inr (.inr (submem (lengthOutput g) hit)))))
  obtain ⟨regs,pc,live⟩ := checked.referenceStatus _ _ entry
  rw [h.input e] at regs
  refine ⟨f,out,pc.trans h.link,live,?_,?_,regs⟩
  · unfold t
    rw [regs]
    change s.regs.rsp + 8 = _
    rw [h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  · have amb := evidence.2.2
    simp only [Quic.HeapFree.X86_64.ambient,Vput2.X86_64.ambient,Prod.mk.injEq] at amb ⊢
    exact ⟨amb.2.2.2.2.2,amb.1,amb.2.1,amb.2.2.1,amb.2.2.2.1,amb.2.2.2.2.1⟩

end Quic.StreamFrame.X86_64
