import Proofs.QuicFramesOutMarked
import Proofs.QuicFramesOutARM64MarkRun

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

variable {m : Bytes} {c : GateUse} {initial : UInt64} {t : Arm64.State}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

def afterMark (c : GateUse) := callOffset (markCall c) + 4

theorem markByte (m : Arm64.Memory) (x : Address) :
    bytes m x.toNat = UInt8.ofBitVec (m.read8 x) :=
  Quic.StreamAdvance.ARM64.bytes_address m x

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
  have sp : t.sp = a.b.fp os.profile := by
    rw [w.sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  have vec : t.vregs = a.initial.vregs := (congrArg Arm64.State.vregs w.ambient).trans act.vectors
  refine ⟨frame,w.pc,sp,?_,?_,?_,?_,?_,?_,?_,?_,?_,w.live,vec,?_⟩
  · exact (w.regs 27 (by decide) (by decide)).trans act.arena
  · exact (w.regs 23 (by decide) (by decide)).trans act.packet
  · exact (w.regs 19 (by decide) (by decide)).trans act.connection
  · exact (w.regs 21 (by decide) (by decide)).trans act.cursor
  · exact (w.regs 22 (by decide) (by decide)).trans act.limit
  · exact (w.regs 24 (by decide) (by decide)).trans act.start
  · exact (w.regs 25 (by decide) (by decide)).trans act.report
  · exact (w.regs 26 (by decide) (by decide)).trans act.sprec
  · exact (w.regs 20 (by decide) (by decide)).trans act.space
  · exact (w.regs 18 (by decide) (by decide)).trans act.platform

end Quic.FramesOut.ARM64
