import Proofs.QuicFrameAckARM64RecoveryRun
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.OnAck.Registered (Batch)

variable {s t : Arm64.State} {m : Bytes} {xs ys : Slots} {next : Address}
    {d : Batch} {loss : DetectLoss.Expected.Input} {es : RecoveryTrace}

theorem recoveryBack (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (savedWords : ∀ v ∈ held a, v ∈ xs)
    (ptr : reg s 20 = a.b.packet+next)
    (old : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18)
    (w : Quic.OnAck.ARM64.Checked (z.invokeAt s) d loss
      (z.grant s h.frame).gone (z.grant s h.frame).detect es t) :
    AtResult a t 584 ∧ reg t 20 = a.b.packet+next ∧
      (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = m v.toNat) := by
  have frame : ∀ v, OnAck.Registered.untouched os.profile z.b v →
      bytes t.mem v.toNat = bytes s.mem v.toNat := w.frame
  obtain ⟨saved,fixed⟩ := z.layout.kept e.geometry (h.bank.restrict savedWords) frame
  obtain ⟨out,result,abi,_,access,_⟩ := w.effect
  obtain ⟨pc,sp,live,vectors,keep,_⟩ := abi
  have back : t.pc = a.b.entry+584 := pc.trans z.ret
  have after : Framed a t := by
    apply h.frame.extend
    exact Quic.StreamAdvance.ARM64.MemoryFrame.weaken access (fun _ hv => z.layout.writableSub hv)
  have stack : t.sp = a.b.fp os.profile := by
    change t.sp = s.sp at sp
    rw [sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have cursor : reg t 20 = reg s 20 := keep 20 (by decide)
  have platform : reg t 18 = reg s 18 := keep 18 (by decide)
  exact ⟨⟨after,back,stack,live,⟨vectors.trans old.1,platform.trans old.2⟩,saved⟩,cursor.trans ptr,fixed⟩

end Quic.FrameAck.ARM64
