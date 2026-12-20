import Proofs.QuicStreamOutX86RecordRun
namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

variable {m : Bytes} {c : Control} {count : UInt64} {t : Cpu}

variable {n : Nat}

def afterRecord (c : Control) := callOffset (recordCall c) + 5

theorem BeforeRecord.back (pre : BeforeRecord a m n c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) :
    let u := invoke a.b (recordCall c) s
    ∀ t, StreamRef.X86_64.Run (a.b.child .record) u t →
    AtRecord a m c u → Active a t (afterRecord c) n := by
  intro u t run h
  have act := pre.active
  have g := e.geometry
  have grant := h.granted e z data
  obtain ⟨_,frame⟩ := h.effect e z data run
  have abi : StreamRef.X86_64.returned := (recordVerified os).callingConvention.2
  obtain ⟨pc,sp,live,regs,ambient⟩ := abi _ _ _ grant run
  have f : Framed a t := by
    apply h.frame.extend
    intro v away
    have same := frame v (fun hit => away (.inr (.inl hit)))
    rw [byteAtAddress,byteAtAddress] at same
    exact congrArg UInt8.toBitVec same
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  simp only [StreamRef.X86_64.nonvolatile,StreamRef.X86_64.ambient,Prod.mk.injEq] at regs ambient
  have same : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := by
    simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨ambient.2.2.2.2.2,ambient.1,ambient.2.1,ambient.2.2.1,ambient.2.2.2.1,ambient.2.2.2.2.1⟩
  exact ⟨f,pc.trans h.link,top,regs.2.2.2.2.2.trans act.arena,regs.2.2.2.2.1.trans act.packet,
    regs.2.1.trans act.stream,regs.1.trans act.connection,regs.2.2.1.trans act.cursor,
    regs.2.2.2.1.trans act.limit,live,ambient.2.2.2.2.2.trans act.direction,same.trans act.ambient⟩

end Quic.StreamOut.X86_64
