import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86StageSize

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

variable {fit : representable a.b.q}

theorem lengthLink (e : Loaded l a) :
    resume a.b .dataSize = continuation (a.calls (lengthSite os.profile)) :=
  resume_eq e .dataSize

theorem enterLength (e : Loaded l a) (z : LengthImage a) (h : BeforeLength a fit s) :
    let t := invoke a.b .dataSize s
    Path engine os.profile a.b [callEvent os.profile a.b .dataSize] s t ∧
      AtLength a fit t ∧
      Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (sizeSlots a.b.q fit) := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child .length) = true := by
    apply (z.executable _ _).2
    change (lengthCode os.profile a.b).Contains (a.b.child .length)
    cases os <;> simp [lengthCode,Region.Contains,Vput2.Contract.textSize,Quic.HeapAlloc.X86_64.OS.profile]
  have path := invokePath .dataSize e act.frame act.pc act.live act.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [act.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b .dataSize) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .dataSize := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have prep : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
      (sizeSlots a.b.q fit) := h.setup.below g hit low mem
  have val := prep.get (i := 40) (w := lengthValue a.b.q fit) (by simp [sizeSlots,lengthSlots])
  exact ⟨path,⟨frame,prep.bank.restrict (by simp),val,rfl,
    act.live,act.direction,sp,h.arg,h.out,ret.trans (lengthLink e)⟩,prep⟩

end Quic.StreamFrame.X86_64
