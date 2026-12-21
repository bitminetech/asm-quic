import Proofs.QuicFramesOutMarked
import Proofs.QuicFramesOutRISCV64MarkRun

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {c : GateUse} {initial : UInt64} {t : RAMMachine}

variable {n : Nat}

def afterMark (c : GateUse) := callOffset (markCall c) + 4

theorem markByte (a : Invocation) (s : RAMMachine) (x : Address) :
    bytes a s x.toNat = UInt8.ofBitVec (mappedRead a.physical s x) := by
  simp [bytes,mappedBytesView,x.isLt]

theorem AtMark.effect (h : AtMark a m c s) (e : Loaded l a)
    (w : MarkPost a c initial s t) :
    CallFrame a t ∧ ∃ u, Marked a.b initial m u ∧
      wordAt u (a.b.packet+40) = Elicit.mark initial.toBitVec ∧
      Installed .linuxRV a.b u (bytes a t) (dataSlots a) := by
  have g := e.geometry
  have ok : canWrite a.b (a.b.packet+40) 8 := ⟨by decide,g.flagAlign,.inr (.inl g.packetFlagsRange)⟩
  let val := Elicit.mark initial.toBitVec
  have patchEq : t.mem = (patch s (a.physical (a.b.packet+40)) 8 val).mem := w.store
  have mem : bytes a t = Quic.StreamFree.Registered.written (bytes a s) (a.b.packet+40) val := by
    rw [bytes_mem_congr patchEq]
    exact store_bytes e (subvalid g.record g.packetFlagsRange) ok val
  have effect := markEffect (flags := initial) g mem (by
    intro i hi
    rw [byteView,Quic.AppFrames.Registered.byteView,markByte,mappedRead,StreamRead.address,e.writeLinear _ _ ok i hi,w.flags i hi]
    rfl)
  have frame : CallFrame a t := by
    refine ⟨?_,?_,h.frame.retains.trans ?_,?_⟩
    · intro r no
      refine (h.frame.regs r no).trans (w.regs r ?_ ?_ ?_ ?_).symm
      all_goals intro eq;subst r;exact no (by simp [duringCall,volatileReg,ScratchRegister])
    · intro i live
      exact (h.frame.ram _ live).trans (w.frame i (fun j hj eq => recordApart e ok j hj (eq ▸ live))).symm
    · intro i live
      rw [w.store]
      exact RetainsRAM.patchList s (a.physical (a.b.packet+40)) (List.range 8)
        (fun j => (val >>> (8 * j)).setWidth 8) i live
    · intro r hr live
      have eq : t.regs.get? r = s.regs.get? r := by
        refine w.regs r ?_ ?_ ?_ ?_
        all_goals intro bad;subst r;simp at hr
      rw [eq]
      exact h.frame.present r hr live
  exact ⟨frame,h.bank.marked g effect mem⟩

theorem BeforeMark.back (pre : BeforeMark l a m n c s) (e : Loaded l a) :
    let u := callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s
    AtMark a m c u → CallFrame a t → MarkPost a c initial u t →
    Active l a t (afterMark c) n := by
  intro u h frame w
  have act := pre.active
  have pc := w.pc
  rw [resume,e.located.entry] at pc
  refine ⟨⟨pc,frame⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 9 _ := act.connection.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 19 _ := act.cursor.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 20 _ := act.limit.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 23 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 24 _ := act.sprec.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 18 _ := act.space.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset (markCall c)) (a.b.child (markCall c).kind) s) 22 _ := act.start.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),w.regs _ (by decide) (by decide) (by decide) (by decide)]
    exact keep

end Quic.FramesOut.RISCV64
