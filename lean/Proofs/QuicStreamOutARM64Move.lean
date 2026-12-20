import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Positive

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def moveLossLog (b : Buffers) : List Event :=
  [⟨b.entry+868,4,[(.read,b.stream+136,16)]⟩,
   ⟨b.entry+872,4,[]⟩,
   ⟨b.entry+876,4,[(.write,b.stream+136,8)]⟩]

theorem moveLossScope (e : Loaded l a) : Scoped os.profile a.b (moveLossLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 868)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+136,16)) (show reads os.profile a.b (a.b.stream+136) 16 from
        .inl (subinside g.streamRange (inside_offset g.slot (d := 136) (by change 136+16 ≤ 352;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 872)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 876)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.stream+136,8)) (headWrite os.profile a.b))) ?_
  exact .empty

theorem moveLoss (e : Loaded l a) (src : DataAt a s 868 q)
    (actual : (reg s 0).toNat = n) (fit : (q.losses.slot 0).first+n < 2^64) :
    ∃ t, Path engine os.profile a.b (moveLossLog a.b) s t ∧
      DataAt a t 880 (moveHead q n) ∧
      (reg t 10).toNat = (q.losses.slot 0).first+n ∧ (reg t 11).toNat = (q.losses.slot 0).stop := by
  have g := e.geometry
  have wr := headWrite os.profile a.b
  obtain ⟨first,last⟩ := LossImage.head (q := q) (src.words e).losses
  obtain ⟨h,m,bank,data⟩ := src
  have sum := wordAdd first actual fit
  have high : reg s 20+136+8 = a.b.stream+144 := by rw [h.stream,BitVec.add_assoc];rfl
  let u := inst868 s
  let v := inst872 u
  let t := inst876 v
  have p0 : s.pc = a.b.entry+868 := h.pc
  have p1 : u.pc = a.b.entry+872 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+876 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have pc : t.pc = a.b.entry+880 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r0 := at_inst868 e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl (g.streamRead (i := 136) (by decide))))
    (h.frame.read e _ _ (by rw [high];exact .inl (g.streamRead (i := 144) (by decide))))
  have r1 := at_inst872 (s := u) e h.frame h.live p1
  have r2 := at_inst876 (s := v) e h.frame h.live p2
    (h.frame.write e _ _ (by rw [show reg v 20 = a.b.stream from h.stream];exact wr))
  have path : Path engine os.profile a.b (moveLossLog a.b) s t := by
    change Path engine os.profile a.b [⟨a.b.entry+868,4,[(.read,reg s 20+136,16)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+876,4,[(.write,reg s 20+136,8)]⟩] v t at r2
    rw [h.stream] at r0 r2
    exact r0.append (r1.append r2)
  have store : t.mem = s.mem.write64 (a.b.stream+136)
      (s.mem.read64 (a.b.stream+136) + reg s 0) := by
    change s.mem.write64 (reg s 20+136) (s.mem.read64 (reg s 20+136) + reg s 0) = _
    rw [h.stream]
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  refine ⟨t,path,⟨⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
    _,bank.writeState g (g.streamRead (i := 136) (by decide)) mem,data.move g sum⟩,?_,?_⟩
  · change (s.mem.read64 (reg s 20+136) + reg s 0).toNat = _
    rw [h.stream];exact sum
  · change (s.mem.read64 (reg s 20+136+8)).toNat = _
    rw [high];exact last

end Quic.StreamOut.ARM64
