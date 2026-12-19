import Proofs.QuicAckFrameTag
import Proofs.QuicAckFrameX86Limit

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

structure ToTag (a : Invocation os) (x : Input) (s : Cpu) : Prop where
  cursor : Cursor a s 0 (selected x).length
  view : SamePacket a.b (original a) (bytes s.mem)
  address : s.regs.rdi = dest a.b x.start

theorem counterCell (e : Loaded l a) :
    Cell os.profile a.b (a.b.fp os.profile + 8) :=
  e.geometry.cell (d := 8) rfl (by cases os <;> decide) (by decide)

theorem Saved.counter (e : Loaded l a) {m : Bytes} (h : Saved a m) (w : Address) :
    Saved a (written m (a.b.fp os.profile + 8) w) := by
  intro j hj
  have fit : 56+8*j+8 ≤ Registered.frame os.profile := by
    change j < 4 at hj
    rw [show Registered.frame os.profile = 88 by cases os <;> rfl];omega
  have e1 : (saveBase a.b + BitVec.ofNat 64 (8*j)).toNat = (a.b.fp os.profile).toNat + (56+8*j) := by
    rw [save_position a j]
    exact Quic.HeapAlloc.Registered.offset_nat e.geometry.frameValid fit (by decide)
  have e2 : (a.b.fp os.profile + 8).toNat = (a.b.fp os.profile).toNat + 8 :=
    Quic.HeapAlloc.Registered.offset_nat e.geometry.frameValid (d := 8) (w := 8) (by change 8+8 ≤ Registered.frame os.profile; cases os <;> decide) (by decide)
  rw [Quic.StreamFree.Registered.wordPreserved _ _ _ _ (by omega)]
  exact h j hj

def counterLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 67,5,[(.write,b.fp p + 8,8)]⟩,⟨b.entry + 72,4,[]⟩]

theorem toTag (e : Loaded l a) (p21 : At a s 67) (q : Limited a x s) :
    ∃ t, Runs a (counterLog os.profile a.b) s t ∧ At a t 76 ∧ ToTag a x t := by
  let u22 := op4c89442408 s
  have r21 := site21 e p21
  obtain ⟨frame,mem⟩ := store_at e p21.frame (t := u22)
    (w := BitVec.ofNat 64 (selected x).length) (.inr (counterCell e).write) (by
      rw [← q.amount,← q.core.sp];rfl)
  have p22 : At a u22 72 := by
    refine ⟨?_,p21.live,frame⟩
    change s.rip + 5 = _
    rw [p21.pc,BitVec.add_assoc];rfl
  let u23 := op498d3c0c u22
  have r22 := site22 e p22
  have p23 : At a u23 76 := by
    refine ⟨?_,p22.live,p22.frame⟩
    change u22.rip + BitVec.ofNat 64 4 = _
    rw [p22.pc,BitVec.add_assoc,← BitVec.ofNat_add]

  have run := r21.append r22
  change bytes u22.mem = written (bytes s.mem) (a.b.fp os.profile + 8) (BitVec.ofNat 64 (selected x).length) at mem
  refine ⟨u23,?_,p23,⟨⟨?_,q.core.sp,q.core.state,q.core.request,q.core.answer,q.core.ambient,q.core.r14,q.core.r15⟩,q.slot,?_⟩,?_,?_⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p21.pc,p22.pc,q.core.sp] at run
    exact run
  · change Saved a (bytes u22.mem)
    rw [mem]
    exact Saved.counter e q.core.saved _
  · change wordAt (bytes u22.mem) _ = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  · change SamePacket _ _ (bytes u22.mem)
    rw [mem]
    exact q.view.trans (SamePacket.store e.geometry (.inr (counterCell e).write) _ _)
  · change s.regs.r12 + s.regs.rcx = _
    rw [q.core.state,q.start];rfl

theorem counterScope (e : Loaded l a) :
    Scoped os.profile a.b (counterLog os.profile a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  unfold counterLog
  refine Scoped.cons (g.observed (d := 67) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (counterCell e).write)))) ?_
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.X86_64
