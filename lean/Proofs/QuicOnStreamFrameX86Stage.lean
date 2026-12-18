import Proofs.QuicOnStreamFrameX86LimitSetup

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem spillApart (e : Loaded load a) (j : Nat) (hj : j < (saved a).length) :
    let loc := saveBase (buffers a) + BitVec.ofNat 64 (8*j)
    loc.toNat+8 ≤ (a.b.args os.profile).toNat ∨ (a.b.args os.profile).toNat+32 ≤ loc.toNat := by
  dsimp only
  rw [save_position]
  have g := e.geometry
  have pos := g.fp_nat
  have room := g.below
  unfold writable at room
  change j < 6 at hj
  have size : Registered.frame os.profile = 88 := by cases os <;> rfl
  have ptr : a.b.args os.profile = a.b.fp os.profile + 0 := by cases os <;> rfl
  rw [ptr]
  simp only [buffers,BitVec.toNat_add,BitVec.toNat_ofNat,show (0 : Address).toNat = 0 by rfl]
  omega

theorem requestFin (e : Loaded load a) (f : Framed a s) :
    wordAt (bytes s.mem) (a.b.request + 40) = BitVec.ofNat 64 a.input.size.fin := by
  have val := (Framed.requestSame e f).read e.geometry 40 (by decide)
  rw [← a.input.final]
  exact val

def stageLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 93, 5, [(.read, p.request + 40, 8)]⟩,
   ⟨p.entry + 98, 5, [(.write, p.limitArgs os.profile, 8)]⟩,
   ⟨p.entry + 103, 5, [(.write, p.limitArgs os.profile + 8, 8)]⟩]

theorem stagePair (e : Loaded load a) (k : Guarded a s 93) :
    ∃ t, Runs a (stageLog os a.b) s t ∧ Guarded a t 108 ∧
      View a.b (bytes t.mem) (bytes s.mem) ∧
      wordAt (bytes t.mem) (a.b.output+8) = wordAt (bytes s.mem) (a.b.output+8) ∧
      Staged a.input os.profile (bytes t.mem) := by
  have g := e.geometry
  have c := k.base
  have req := requestCell g 40 (by decide) (by decide)
  obtain ⟨l,r,next⟩ := limitLocals g
  have pos : frameBase (buffers a) + 16 = a.b.limitArgs os.profile := by
    rw [limitPos,argPos]
    cases os <;> rfl
  have p25 := c.atPC k.pc
  have val : s.mem.readSize .q (a.b.request + 40) = BitVec.ofNat 64 a.input.size.fin :=
    (read_word _ _ req.fit).trans (requestFin e c.frame)
  have sp : s.regs.rsp+16 = a.b.limitArgs os.profile := by rw [c.sp,pos]
  have sp' : s.regs.rsp+24 = a.b.limitArgs os.profile+8 := by rw [← sp,BitVec.add_assoc]; rfl
  let u26 := op498b442428 s
  have r25 := site25 e p25
  have p26 : At a u26 98 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p25.pc,BitVec.add_assoc]; rfl
  let u27 := op48895c2410 u26
  have r26 := site26 e p26
  obtain ⟨f,m⟩ := store_at e p26.frame (t := u27) (w := stop a.input) (.inr l.cell.write)
    (by change s.mem.writeSize .q (s.regs.rsp+16) s.regs.rbx = _; rw [sp,k.stop]; rfl)
  have p27 : At a u27 103 := by
    refine ⟨?_,c.live,f⟩
    change u26.rip + 5 = _
    rw [p26.pc,BitVec.add_assoc]; rfl
  let u28 := op4889442418 u27
  have r27 := site27 e p27
  obtain ⟨frame,n⟩ := store_at e p27.frame (t := u28) (w := BitVec.ofNat 64 a.input.size.fin)
    (.inr r.cell.write) (by
      change u27.mem.writeSize .q (s.regs.rsp+24) (s.mem.readSize .q (s.regs.r12+40)) = _
      rw [sp',k.inputAddr,val])
  have eq : bytes u28.mem = stageWords os.profile a.input (bytes s.mem) := by rw [n,m]; rfl
  refine ⟨u28,?_,⟨⟨frame,fun _ _ => rfl,?_,c.live,c.ambient,c.sp⟩,
    ?_,k.state,k.output,k.inputAddr,k.payload,k.stop,k.ptr⟩,?_,?_,?_⟩
  · have path := r25.append (r26.append r27)
    have l1 : u26.regs.rsp+16 = a.b.limitArgs os.profile := sp
    have l2 : u27.regs.rsp+24 = a.b.limitArgs os.profile+8 := sp'
    simp only [observe,List.cons_append,List.nil_append,p25.pc,p26.pc,p27.pc,Ea.addr,Ea.offset,
      Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false,k.inputAddr,l1,l2] at path
    exact path
  · rw [eq,stageWords]
    exact r.spill (spillApart e) (l.spill (spillApart e) c.spill _) _
  · change u27.rip + 5 = _
    rw [p27.pc,BitVec.add_assoc]; rfl
  · rw [eq,stageWords]
    exact (c.view.stack g l.cell.read _).stack g r.cell.read _
  · rw [eq,stageWords,stackKeeps g r.cell.read,stackKeeps g l.cell.read]
  · rw [eq]; exact staged g _ _

end Quic.OnStreamFrame.X86_64
