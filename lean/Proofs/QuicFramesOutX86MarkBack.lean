import Proofs.QuicFramesOutMarked
import Proofs.QuicFramesOutX86MarkRun

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {m : Bytes} {c : GateUse} {initial : UInt64} {t : Cpu}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

def afterMark (c : GateUse) := callOffset (markCall c) + 5

theorem markByte (m : Mem) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read x) :=
  Quic.StreamAdvance.X86_64.bytes_address m x

theorem AtMark.effect (h : AtMark a m c s) (e : Loaded l a)
    (w : MarkPost s t (resume a.b (markCall c)) (a.b.packet+40) (Elicit.mark initial.toBitVec)) :
    Framed a t ∧ ∃ u, Marked a.b initial m u ∧
      wordAt u (a.b.packet+40) = Elicit.mark initial.toBitVec ∧
      Installed os.profile a.b u (bytes t.mem) (dataSlots a) := by
  have g := e.geometry
  obtain ⟨frame,mem⟩ := store_at e h.frame (.inr (.inl g.packetFlagsRange)) w.store
  have effect := markEffect (flags := initial) g mem (by
    intro i hi
    rw [byteView,Quic.AppFrames.Registered.byteView,markByte]
    exact w.flags i hi)
  exact ⟨frame,h.bank.marked g effect mem⟩

theorem BeforeMark.back (pre : BeforeMark a m n c s) (e : Loaded l a) :
    let u := invoke a.b (markCall c) s
    AtMark a m c u → Framed a t → MarkPost u t (resume a.b (markCall c)) (a.b.packet+40) (Elicit.mark initial.toBitVec) →
    Active a t (afterMark c) n := by
  intro u h frame w
  have act := pre.active
  have sp : t.regs.rsp = a.b.fp os.profile := by
    rw [w.regs]
    change u.regs.rsp + 8 = _
    rw [h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  have ambient := w.ambient
  simp only [Elicit.X86_64.ambient,Prod.mk.injEq] at ambient
  have same : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u := by
    simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨ambient.2.2.2.2.2,ambient.1,ambient.2.1,ambient.2.2.1,ambient.2.2.2.1,ambient.2.2.2.2.1⟩
  refine ⟨frame,w.pc,sp,?_,?_,?_,?_,?_,?_,w.live,ambient.2.2.2.2.2.trans act.direction,same.trans act.ambient⟩
  · rw [w.regs];exact act.arena
  · rw [w.regs];exact act.sprec
  · rw [w.regs];exact act.space
  · rw [w.regs];exact act.connection
  · rw [w.regs];exact act.cursor
  · rw [w.regs];exact act.limit

end Quic.FramesOut.X86_64
