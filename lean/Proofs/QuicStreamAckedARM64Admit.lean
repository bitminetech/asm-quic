import Proofs.QuicStreamAckedAccessList
import Proofs.QuicStreamAckedARM64LaunchData
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}

theorem Inserting.entered (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    RangesAdd.Registered.Entered (insertModel os) (d.load (addSite b)) s := by
  have bound := bound_calls e d
  have dst := destination bound (addSite b)
  have ret := continuation_eq bound (addSite b)
  refine ⟨?_,h.loans e env q⟩
  let l' := d.load (addSite b)
  change RangesAdd.ARM64.Admitted os.profile l' s
  have lay : RangesAdd.ARM64.layout l' s = addLayout (buffers a) (input a).stream l' := h.layout _
  have size : RangesAdd.Registered.listBytes (RangesAdd.ARM64.memoryBytes s.mem)
      (RangesAdd.ARM64.layout l' s) = 104 := by
    rw [lay]; exact Handoff.listSize q _
  refine ⟨h.linked e env q,h.pc.trans dst.symm,h.running,h.image env,?_,?_,?_,?_,?_⟩
  · intro i w fit
    rw [RangesAdd.Registered.listLoan,size] at fit
    rw [RangesAdd.Registered.listLoan,lay]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inl (Handoff.listArea q (i := i) (w := w) fit).2))
  · intro i w fit
    rw [RangesAdd.Registered.listLoan,size] at fit
    rw [RangesAdd.Registered.listLoan,lay,h.writes.writeable]
    exact e.writable _ _ (Or.inl (Handoff.listArea q (i := i) (w := w) fit).2)
  · rw [lay]
    intro i w fit
    exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.argument (i := i) (w := w) fit).2)))
  · rw [lay]
    exact h.link.trans ret.symm
  · rw [lay]
    change (continuation (d.load (addSite b))).toNat % 4 = 0
    rw [ret]
    have start := (e.wrapperImage ⟨0,by decide⟩).1
    change (l.actualEntry + 0).toNat % 4 = 0 at start
    rw [show l.actualEntry + 0 = l.actualEntry from BitVec.add_zero _] at start
    have aligned : resumeOffset (addSite b) % 4 = 0 := by cases b <;> decide
    unfold linkPC
    rw [bound.base,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

end Quic.StreamAcked.ARM64
