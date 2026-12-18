import Proofs.QuicDerTimeX86Store

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {n i : Nat}

theorem framePair (e : Loaded load a) (f : Framed a s) (v w : Address)
    (ok : inside ((buffers a).scratch os.profile) v 2)
    (eq : t.mem = s.mem.writeSize .w v w) : Framed a t := by
  apply f.extend
  rw [eq]
  intro q no
  exact Quic.HeapAlloc.X86_64.writeN_other s.mem v q w 2
    (fun j hj h => no (h ▸ e.geometry.write_byte (.inr ok) hj))

def copyLog0 (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  [⟨b.entry + 101,3,[(.read,fromField b n i 0,2)]⟩,
   ⟨b.entry + 104,5,[(.write,toStage os.profile b 0,2)]⟩]

theorem copy0 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 0+2 ≤ count n i) (it : Iteration a s n i 101)
    (sofar : Copied os.profile a.b (piece a.input n i) 0 (bytes s.mem)) :
    ∃ t, Runs a (copyLog0 a.b n i os) s t ∧ Iteration a t n i 109 ∧
      Copied os.profile a.b (piece a.input n i) 2 (bytes t.mem) := by
  have g := e.geometry
  have rd := e.source.fieldInside g sh hi fit (by decide)
  have wr := g.copyArea (k := 0) (w := 2) (by decide)
  have src : s.regs.rbx + 0 = fromField a.b n i 0 := by rw [it.cursor.pos]; rfl
  have dst : s.regs.rsp + 8 = toStage os.profile a.b 0 := by
    rw [it.stack,toStage,stageBase]
    bv_omega
  let u := op668b03 s
  let v := op6689442408 u
  have p := it.atPC
  have m : At a u 104 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have first := site27 e p
  have last := site28 e m
  have mem : v.mem = s.mem.writeSize .w (toStage os.profile a.b 0)
      (Value.trunc .w (Value.writeView .w s.regs.rax
        (s.mem.readSize .w (fromField a.b n i 0)))) := by rw [←src,←dst];rfl
  have frame : Framed a v := framePair e p.frame _ _ wr mem
  have moveEq : bytes v.mem = Registered.move os.profile a.b n i 0 2 (bytes s.mem) := by
    rw [mem]
    exact copyPair _ _ _ _ (subvalid g.window rd) (subvalid g.scratch wr)
  have change : Work os.profile a.b (bytes s.mem) (bytes v.mem) := by
    rw [moveEq]
    exact Work.stage (k := 0) (w := 2) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,⟨?_,m.live,frame⟩,it.stack⟩,?_⟩
  · have path := first.append last
    have ud : u.regs.rsp + 8 = toStage os.profile a.b 0 := dst
    simp only [observe,List.cons_append,List.nil_append,p.pc,m.pc,Ea.addr,Ea.offset,Regs.get,
      Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false] at path
    rw [it.cursor.pos,ud] at path
    unfold copyLog0 fromField
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.tag,c.ambient⟩
  · change u.rip + 5 = _
    rw [m.pc,BitVec.add_assoc]
    rfl
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

def copyLog2 (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  [⟨b.entry + 115,4,[(.read,fromField b n i 2,2)]⟩,
   ⟨b.entry + 119,5,[(.write,toStage os.profile b 2,2)]⟩]

theorem copy2 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 2+2 ≤ count n i) (it : Iteration a s n i 115)
    (sofar : Copied os.profile a.b (piece a.input n i) 2 (bytes s.mem)) :
    ∃ t, Runs a (copyLog2 a.b n i os) s t ∧ Iteration a t n i 124 ∧
      Copied os.profile a.b (piece a.input n i) 4 (bytes t.mem) := by
  have g := e.geometry
  have rd := e.source.fieldInside g sh hi fit (by decide)
  have wr := g.copyArea (k := 2) (w := 2) (by decide)
  have src : s.regs.rbx + 2 = fromField a.b n i 2 := by rw [it.cursor.pos]; rfl
  have dst : s.regs.rsp + 10 = toStage os.profile a.b 2 := by
    rw [it.stack,toStage,stageBase]
    bv_omega
  let u := op668b4302 s
  let v := op668944240a u
  have p := it.atPC
  have m : At a u 119 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have first := site31 e p
  have last := site32 e m
  have mem : v.mem = s.mem.writeSize .w (toStage os.profile a.b 2)
      (Value.trunc .w (Value.writeView .w s.regs.rax
        (s.mem.readSize .w (fromField a.b n i 2)))) := by rw [←src,←dst];rfl
  have frame : Framed a v := framePair e p.frame _ _ wr mem
  have moveEq : bytes v.mem = Registered.move os.profile a.b n i 2 2 (bytes s.mem) := by
    rw [mem]
    exact copyPair _ _ _ _ (subvalid g.window rd) (subvalid g.scratch wr)
  have change : Work os.profile a.b (bytes s.mem) (bytes v.mem) := by
    rw [moveEq]
    exact Work.stage (k := 2) (w := 2) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,⟨?_,m.live,frame⟩,it.stack⟩,?_⟩
  · have path := first.append last
    have ud : u.regs.rsp + 10 = toStage os.profile a.b 2 := dst
    simp only [observe,List.cons_append,List.nil_append,p.pc,m.pc,Ea.addr,Ea.offset,Regs.get,
      Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false] at path
    rw [src,ud] at path
    exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.tag,c.ambient⟩
  · change u.rip + 5 = _
    rw [m.pc,BitVec.add_assoc]
    rfl
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

end Quic.DerTime.X86_64
