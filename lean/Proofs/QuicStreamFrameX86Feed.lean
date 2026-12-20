import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86FeedSites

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

def feedPC : Field → Nat
  | .streamID => 361
  | .streamOffset => 373

def feedLog (p : Profile) (b : Buffers) (j : Field) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (feedPC j),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (feedPC j+5),5,[(.read,j.out p b,8)]⟩]

theorem feedScope (e : Loaded l a) (j : Field) :
    Scoped os.profile a.b (feedLog os.profile a.b j) := by
  have g := e.geometry
  unfold feedLog
  refine Scoped.cons (g.observed (d := feedPC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := feedPC j+5)
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,j.out os.profile a.b,8)) (show reads os.profile a.b (j.out os.profile a.b) 8 from
        .inr (.inr (.inr (.inr (subinside (j.outStack g) (includes (by change 8 ≤ 16;decide))))))))) ?_
  exact .empty

variable {fit : representable a.b.q} {j : Field}

theorem beginField (e : Loaded l a) (w : Writing a fit s (feedPC j) (beforeField a.b.q fit j)) :
    ∃ t, Path engine os.profile a.b (feedLog os.profile a.b j) s t ∧
      Moving a fit j t 0 (j.encoded a.b.q fit).length := by
  have h := w.exitAt
  have g := e.geometry
  have data := w.filled.field g j
  have room : inside (a.b.stack os.profile) (j.out os.profile a.b) 8 :=
    subinside (j.outStack g) (includes (by change 8 ≤ 16;decide))
  have len : s.mem.readSize .q (j.out os.profile a.b) =
      BitVec.ofNat 64 (j.encoded a.b.q fit).length :=
    (Quic.TPWrite.X86_64.read_word _ _ (j.widthValid g)).trans data.size
  have entry : progressPC j (j.encoded a.b.q fit).length = loopPC j := by
    rfl
  cases j
  · have ptr : s.regs.rsp+8 = Field.streamID.out os.profile a.b := by rw [h.sp];exact localCell 8
    have src : s.regs.rsp+16 = fieldSource os.profile a.b .streamID 0 := by
      rw [h.sp,fieldSource,Vput.wireAddress,Field.out,localPtr,
        show bodyStart os.profile = 0 by cases os <;> rfl,BitVec.add_assoc];rfl
    let u := inst361 s
    let t := inst366 u
    have p0 : s.rip = a.b.entry+361 := h.pc
    have p1 : u.rip = a.b.entry+366 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : t.rip = a.b.entry+371 := by
      change u.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst361 e h.frame h.live p0
    have r1 := at_inst366 (s := u) e h.frame h.live p1
    have path : Path engine os.profile a.b (feedLog os.profile a.b .streamID) s t := by
      have atSP : u.regs.rsp+8 = Field.streamID.out os.profile a.b := ptr
      rw [feedLog,← atSP]
      simpa [observe,Ea.addr,Ea.offset,Regs.get,p0,p1,feedPC] using r0.append r1
    refine ⟨t,path,?_,Nat.zero_add _,src,?_⟩
    · rw [entry,partialStart]
      exact ⟨⟨h.frame,h.live,p2,h.sp,h.ambient,h.bank⟩,w.filled,w.dest,w.stream,w.request,
        w.packet,w.report,w.direction⟩
    · rw [← ptr] at len;exact len
  · have ptr : s.regs.rsp+24 = Field.streamOffset.out os.profile a.b := by rw [h.sp];exact localCell 24
    have src : s.regs.rsp+32 = fieldSource os.profile a.b .streamOffset 0 := by
      rw [h.sp,fieldSource,Vput.wireAddress,Field.out,localPtr,
        show bodyStart os.profile = 0 by cases os <;> rfl,BitVec.add_assoc];rfl
    let u := inst373 s
    let t := inst378 u
    have p0 : s.rip = a.b.entry+373 := h.pc
    have p1 : u.rip = a.b.entry+378 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : t.rip = a.b.entry+383 := by
      change u.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst373 e h.frame h.live p0
    have r1 := at_inst378 (s := u) e h.frame h.live p1
    have path : Path engine os.profile a.b (feedLog os.profile a.b .streamOffset) s t := by
      have atSP : u.regs.rsp+24 = Field.streamOffset.out os.profile a.b := ptr
      rw [feedLog,← atSP]
      simpa [observe,Ea.addr,Ea.offset,Regs.get,p0,p1,feedPC] using r0.append r1
    refine ⟨t,path,?_,Nat.zero_add _,src,?_⟩
    · rw [entry,partialStart]
      exact ⟨⟨h.frame,h.live,p2,h.sp,h.ambient,h.bank⟩,w.filled,w.dest,w.stream,w.request,
        w.packet,w.report,w.direction⟩
    · rw [← ptr] at len;exact len

end Quic.StreamFrame.X86_64
