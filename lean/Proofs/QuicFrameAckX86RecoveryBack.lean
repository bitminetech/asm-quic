import Proofs.QuicFrameAckX86RecoveryRun
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.OnAck.Registered (Batch)

variable {s t : Cpu} {m : Bytes} {xs ys : Slots} {next : Address}
    {d : Batch} {loss : DetectLoss.Expected.Input} {es : RecoveryTrace}

theorem recoveryBack (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (savedWords : ∀ v ∈ held a, v ∈ xs)
    (ptr : s.regs.rbp = a.b.packet+next)
    (old : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial)
    (w : Quic.OnAck.X86_64.Checked (z.invokeAt s) d loss
      (z.grant s h.frame).gone (z.grant s h.frame).detect es t) :
    AtResult a t 718 ∧ t.regs.rbp = a.b.packet+next ∧
      (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = m v.toNat) := by
  have frame : ∀ v, OnAck.Registered.untouched os.profile z.b v →
      bytes t.mem v.toNat = bytes s.mem v.toNat := w.frame
  obtain ⟨saved,fixed⟩ := z.layout.kept e.geometry (h.bank.restrict savedWords) frame
  obtain ⟨out,result,abi,_,_⟩ := w.effect
  obtain ⟨pc,sp,live,keep,ambient⟩ := abi
  have back : t.rip = a.b.entry+718 := pc.trans z.ret
  have stack : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = s.regs.rsp + 8 at sp
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    exact BitVec.sub_add_cancel _ _
  have after : Framed a t := by
    apply h.frame.extend
    intro v no
    have away : OnAck.Registered.untouched os.profile z.b v :=
      ⟨fun yes => no (z.layout.writableSub (.inl yes)),fun yes => no (z.layout.writableSub (.inr yes))⟩
    have eq := frame v away
    change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
    exact congrArg UInt8.toBitVec eq
  have cursor : t.regs.rbp = s.regs.rbp := keep .rbp (by simp [Quic.HeapFree.X86_64.preserved])
  exact ⟨⟨after,back,stack,live,ambient.trans old,saved⟩,cursor.trans ptr,fixed⟩

end Quic.FrameAck.X86_64
