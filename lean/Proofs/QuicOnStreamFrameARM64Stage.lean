import Proofs.QuicOnStreamFrameARM64LimitSetup

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem spillApart (e : Loaded load a) (j : Nat) (hj : j < (saved a).length) :
    let loc := saveBase (buffers a) + BitVec.ofNat 64 (8*j)
    loc.toNat+8 ≤ (a.b.args os.profile).toNat ∨ (a.b.args os.profile).toNat+32 ≤ loc.toNat := by
  dsimp only
  rw [save_position]
  have g := e.geometry
  have pos := g.fp_nat
  have room := g.below
  unfold writable at room
  change j < 12 at hj
  have size : Registered.frame os.profile = 128 := by cases os <;> rfl
  have ptr : a.b.args os.profile = a.b.fp os.profile + 96 := by cases os <;> rfl
  rw [ptr]
  simp only [buffers,BitVec.toNat_add,BitVec.toNat_ofNat,show (96 : Address).toNat = 96 by rfl]
  omega

theorem requestFin (e : Loaded load a) (f : Framed a s) :
    wordAt (bytes s.mem) (a.b.request + 40) = BitVec.ofNat 64 a.input.size.fin := by
  have val := (Framed.requestSame e f).read e.geometry 40 (by decide)
  rw [← a.input.final]
  exact val

def stageLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 96, 4, [(.read, p.request + 40, 8)]⟩,
   ⟨p.entry + 100, 4, [(.write, p.limitArgs os.profile, 16)]⟩]

theorem stagePair (e : Loaded load a) (k : Guarded a s 96) :
    ∃ t, Runs a (stageLog os a.b) s t ∧ Guarded a t 104 ∧
      View a.b (bytes t.mem) (bytes s.mem) ∧
      wordAt (bytes t.mem) (a.b.output+8) = wordAt (bytes s.mem) (a.b.output+8) ∧
      Staged a.input os.profile (bytes t.mem) := by
  have g := e.geometry
  have c := k.base
  have req := requestCell g 40 (by decide) (by decide)
  obtain ⟨l,r,next⟩ := limitLocals g
  have pos : frameBase (buffers a) + 96 = a.b.limitArgs os.profile := by
    rw [limitPos,argPos]
    cases os <;> rfl
  have p24 := c.atPC k.pc
  have val : s.mem.read64 (a.b.request + 40) = BitVec.ofNat 64 a.input.size.fin :=
    (read_word _ _ req.fit).trans (requestFin e c.frame)
  let u25 := opf9401689 s
  have r24 := site24 e p24 (by rw [k.inputAddr]; exact Framed.read e c.frame _ _ (.inl req.hit))
  have p25 : At a u25 100 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]; rfl
  have sp : u25.sp = frameBase (buffers a) := c.sp
  have fin : reg u25 9 = BitVec.ofNat 64 a.input.size.fin := by
    change s.mem.read64 (reg s 20 + 40) = _
    rw [k.inputAddr,val]
  have r25 := site25 e p25 (aligned_sp e sp)
    (by rw [sp,pos]; exact Framed.write e c.frame _ _ (.inr (.inr l.cell.write)))
    (by rw [sp,pos]; exact Framed.write e c.frame _ _ (.inr (.inr r.cell.write)))
  let u26 := opa90627f8 u25
  let mid := {s with mem := s.mem.write64 (a.b.limitArgs os.profile) (stop a.input)}
  obtain ⟨f,m⟩ := store_at e c.frame (t := mid) (w := stop a.input) (.inr l.cell.write) rfl
  obtain ⟨frame,n⟩ := store_at e f (t := u26) (w := BitVec.ofNat 64 a.input.size.fin)
    (.inr r.cell.write) (by
      unfold u26 opa90627f8
      dsimp only
      rw [sp,pos,fin,show reg u25 24 = stop a.input from k.stop]
      rfl)
  have eq : bytes u26.mem = stageWords os.profile a.input (bytes s.mem) := by rw [n,m]; rfl
  refine ⟨u26,?_,⟨⟨frame,fun _ _ => rfl,?_,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    ?_,k.status,k.state,k.output,k.inputAddr,k.payload,k.offset,k.stop,k.slot,k.ptr⟩,?_,?_,?_⟩
  · have path := r24.append r25
    simp only [observe,k.inputAddr,sp,pos,List.cons_append,List.nil_append] at path
    exact path
  · rw [eq,stageWords]
    exact r.spill (spillApart e) (l.spill (spillApart e) c.spill _) _
  · change u25.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]; rfl
  · rw [eq,stageWords]
    exact (c.view.stack g l.cell.read _).stack g r.cell.read _
  · rw [eq,stageWords,stackKeeps g r.cell.read,stackKeeps g l.cell.read]
  · rw [eq]; exact staged g _ _

end Quic.OnStreamFrame.ARM64
