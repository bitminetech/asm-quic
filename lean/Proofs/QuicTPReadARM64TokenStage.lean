import Proofs.QuicTPReadARM64TokenCopySites
import Proofs.QuicTPReadTokenWords

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tokenStageLog (p : Profile) (b : Buffers) (cur : Address) : List Event :=
  [⟨b.entry+864,4,[(.read,cur,8)]⟩,
   ⟨b.entry+868,4,[(.read,cur+8,8)]⟩,
   ⟨b.entry+872,4,[(.write,tokenBase p b,16)]⟩,
   ⟨b.entry+876,4,[]⟩]

theorem tokenStageScope (e : Loaded l a) (seg : Segment a.b m cur last v) (sz : v.length = 16) :
    Scoped os.profile a.b (tokenStageLog os.profile a.b cur) := by
  have g := e.geometry
  obtain ⟨lo,hi⟩ := seg.tokenParts sz
  refine Scoped.cons (g.observed (d := 864) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,cur,8)) (show reads os.profile a.b cur 8 from .inr (.inl lo)))) ?_
  refine Scoped.cons (g.observed (d := 868) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,cur+8,8)) (show reads os.profile a.b (cur+8) 8 from .inr (.inl hi)))) ?_
  refine Scoped.cons (g.observed (d := 872) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,tokenBase os.profile a.b,16))
      (show writes os.profile a.b (tokenBase os.profile a.b) 16 from .inr g.tokenWritable))) ?_
  exact Scoped.cons (g.observed (d := 876) (by rw [size os];decide) (by decide) noAccess) .empty

theorem tokenStage (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s 864 cur wire q 2) (finish : reg s 26 = last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v)
    (fresh : 2 ∉ q.seen) (sz : v.length = 16) :
    ∃ t, Route engine os.profile a.b c ((tokenStageLog os.profile a.b cur).map Observation.step) s t ∧
      LoopAt a t 1068 cur wire (tokenState q v) ∧ reg t 26 = last := by
  have g := e.geometry
  obtain ⟨lo,hi⟩ := seg.tokenParts sz
  have r0 := tokenMoveStep0 e h.frame h.live h.pc
    (by rw [h.cursor,show cur + 0 = cur by simp];exact Framed.read e h.frame _ _ (.inr (.inl lo)))
  let u := tokenMove0 s
  have p1 : u.pc = a.b.entry + 868 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have cur1 : reg u 21 = cur := h.cursor
  have r1 := tokenMoveStep1 (s := u) e h.frame h.live p1
    (by rw [cur1];exact Framed.read e h.frame _ _ (.inr (.inl hi)))
  let w := tokenMove1 u
  have p2 : w.pc = a.b.entry + 872 := by
    change u.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have low : reg w 9 = wordAt (bytes s.mem) cur := by
    change s.mem.read64 (reg s 21+0) = _
    rw [h.cursor,show cur + 0 = cur by simp,read_word _ _ (subvalid g.input lo)]
  have high : reg w 10 = wordAt (bytes s.mem) (cur+8) := by
    change s.mem.read64 (reg u 21+8) = _
    rw [cur1,read_word _ _ (subvalid g.input hi)]
  have sp : w.sp = a.b.fp os.profile := h.sp
  have addr : w.sp+232 = tokenBase os.profile a.b := by rw [sp];cases os <;> rfl
  have wa : writes os.profile a.b (tokenBase os.profile a.b) 8 :=
    .inr (g.frameWord (by cases os <;> decide) (by decide))
  have wb : writes os.profile a.b (tokenBase os.profile a.b+8) 8 := by
    rw [show tokenBase os.profile a.b+8 = cell os.profile a.b 240 by
      unfold tokenBase cell;rw [BitVec.add_assoc];cases os <;> rfl]
    exact .inr (g.frameWord (by cases os <;> decide) (by decide))
  have al : w.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [sp];exact g.fp_aligned)
  have r2 := tokenMoveStep2 (s := w) e h.frame h.live p2 al
    (by rw [addr];exact Framed.write e h.frame _ _ wa)
    (by rw [addr];exact Framed.write e h.frame _ _ wb)
  let mid := {w with mem := w.mem.write64 (w.sp+232) (reg w 9)}
  let y := tokenMove2 w
  obtain ⟨fm,m1⟩ := store_at (s := w) (t := mid) (w := wordAt (bytes s.mem) cur)
    e h.frame wa (by rw [← addr,← low])
  obtain ⟨fy,m2⟩ := store_at (s := mid) (t := y) (w := wordAt (bytes s.mem) (cur+8))
    e fm wb (by rw [← addr,← high];rfl)
  obtain ⟨change,read⟩ := tokenPair g (h.mem.words.segment g seg) sz m1 m2
  have free : TokenFree os.profile (saved a.initial) := by
    intro i mem
    have base : stageOffset os.profile = 160 := by cases os <;> rfl
    simp [saved] at mem
    omega
  have mem := h.mem.installToken g fresh free change read
  have p3 : y.pc = a.b.entry + 876 := by
    change w.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := tokenMoveStep3 e fy h.live p3
  let t := tokenMove3 y
  have pc : t.pc = a.b.entry + 1068 := by
    change y.pc + 192 = _
    rw [p3,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (tokenStageLog os.profile a.b cur) s t := by
    have steps := ((r0.append r1).append r2).append r3
    have log : [observe a.b.entry 216 s,observe a.b.entry 217 u,
        observe a.b.entry 218 w,observe a.b.entry 219 y] = tokenStageLog os.profile a.b cur := by
      change ([⟨a.b.entry+864,4,[(.read,reg s 21,8)]⟩,
        ⟨a.b.entry+868,4,[(.read,reg u 21+8,8)]⟩,⟨a.b.entry+872,4,[(.write,w.sp+232,16)]⟩,
        ⟨a.b.entry+876,4,[]⟩] : List Event) = _
      rw [h.cursor,cur1,addr];rfl
    rw [← log];exact steps
  exact ⟨t,.block path (tokenStageScope e seg sz),
    ⟨fy,h.live,pc,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,mem⟩,finish⟩

end Quic.TPRead.ARM64
