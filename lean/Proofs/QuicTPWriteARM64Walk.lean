import Proofs.QuicTPWriteARM64Byte

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

open Quic.Put24.Contract (Profile)

variable {off i : Nat}

structure Moving (a : Invocation os) (k : Fin 8) (ptr : Address) (xs : List UInt8)
    (off : Nat) (s t : State) (i : Nat) : Prop where
  pc : At a t (moveBase k + (if i = xs.length then 20 else 4))
  data : Copying os.profile a.b (bytes s.mem) (bytes t.mem) off ptr xs i
  dst : reg t 0 = dest a.b (off + i)
  src : reg t 1 = source ptr i
  limit : reg t 2 = BitVec.ofNat 64 (xs.length - i)
  sp : t.sp = a.b.fp os.profile
  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

def walkStep (ptr : Address) (b : Buffers) (k : Fin 8) (off i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (moveBase k + 4),4,[(.read,source ptr i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 8),4,[(.write,dest b (off + i),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 12),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (moveBase k + 16),4,[]⟩]

def walkLog (ptr : Address) (b : Buffers) (k : Fin 8) (off i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => walkStep ptr b k off i ++ walkLog ptr b k off (i+1) n

structure Copied (a : Invocation os) (k : Fin 8) (ptr : Address) (xs : List UInt8)
    (off : Nat) (s t : State) : Prop where
  pc : At a t (moveBase k + 20)
  data : Copying os.profile a.b (bytes s.mem) (bytes t.mem) off ptr xs xs.length
  dst : reg t 0 = dest a.b (off+xs.length)
  sp : t.sp = a.b.fp os.profile
  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

theorem cmpNE (x y : Address) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change (!ConditionHolds .EQ _) = _
  rw [h]
  by_cases eq : x = y <;> simp [eq]

theorem subOne (x y : Address) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

theorem move (e : Loaded l a) (h : Moving a k ptr xs off s t i)
    (hi : i < xs.length) :
    ∃ u, Runs a (walkStep ptr a.b k off i) t u ∧ Moving a k ptr xs off s u (i+1) := by
  have g := e.geometry
  have le := h.data.fit
  have hp := h.pc
  rw [if_neg (Nat.ne_of_lt hi)] at hp
  have read : reads os.profile a.b (reg t 1) 1 := by
    rw [h.src]
    exact (h.data.wire.scope i hi).elim Or.inl (fun hit => .inr (.inr (.inr hit)))
  have write : a.b.arena.Contains (reg t 0) := by
    rw [h.dst]
    exact g.packetByte (by have := h.data.fit;omega)
  let u := op38401423 t
  let w := op38001403 u
  let y := opf1000442 w
  have r := moveAt4 e hp (Framed.read e hp.frame _ _ read)
  have pu : At a u (moveBase k + 8) := by
    refine ⟨?_,hp.live,hp.frame⟩
    change t.pc + BitVec.ofNat 64 4 = _
    rw [hp.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have a0 : reg u 0 = reg t 0 := rfl
  have r1 := moveAt8 e pu (Framed.write e pu.frame _ _ (.inr (.inl ⟨write.1,write.2⟩)))
  have pw : At a w (moveBase k + 12) := by
    refine ⟨?_,pu.live,Framed.extend pu.frame (byteFrame _ write _)⟩
    change u.pc + BitVec.ofNat 64 4 = _
    rw [pu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r2 := moveAt12 e pw
  have py : At a y (moveBase k + 16) := by
    refine ⟨?_,pw.live,pw.frame⟩
    change w.pc + BitVec.ofNat 64 4 = _
    rw [pw.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r3 := moveAt16 e py
  have dst : reg y 0 = dest a.b (off + (i+1)) := by
    change reg t 0 + 1 = _
    rw [h.dst]
    exact dest_add a.b (off+i) 1
  have src : reg y 1 = source ptr (i+1) := by
    change reg t 1 + 1 = _
    rw [h.src,source_add]
  have limit : reg y 2 = BitVec.ofNat 64 (xs.length - (i+1)) := by
    change (AddWithCarry64 (reg t 2) (~~~1#64) true).1 = _
    have hd : xs.length - i = xs.length-(i+1)+1 := by omega
    rw [subOne,h.limit,hd,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)
  have branch : ConditionHolds .NE y.pstate = decide (i+1 ≠ xs.length) := by
    change ConditionHolds .NE (AddWithCarry64 (reg t 2) (~~~1#64) true).2 = _
    rw [cmpNE,h.limit]
    have iff : BitVec.ofNat 64 (xs.length - i) = 1#64 ↔ i+1 = xs.length := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]
      change _ % _ = 1 ↔ _
      omega
    simp only [Ne,iff]
  have copied : Copying os.profile a.b (bytes s.mem) (bytes y.mem) off ptr xs (i+1) := by
    apply h.data.step g hi
    have val : bytes t.mem (reg t 1).toNat = UInt8.ofBitVec (t.mem.read8 (reg t 1)) :=
      Quic.StreamAdvance.ARM64.bytes_address _ _
    rw [← h.dst,← h.src,val]
    have val4 : (reg u 3).setWidth 8 = t.mem.read8 (reg t 1) := by
      change ((t.mem.read8 (reg t 1)).setWidth 64).setWidth 8 = _
      simp
    change ByteWrite _ (bytes (t.mem.write8 (reg t 0) ((reg u 3).setWidth 8))) _ _
    rw [val4]
    exact byteWrite t.mem (reg t 0) _
  have kept (j : BitVec 5) (high : 18 ≤ j.toNat) (lt : j.toNat < 30) : y.regs.read j = s.regs.read j := by
    refine Eq.trans ?_ (h.kept j high lt)
    change ((((t.regs.write 1 _).write 3 _).write 0 _).write 2 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 1 by bv_omega),
      if_neg (show j ≠ 3 by bv_omega),if_neg (show j ≠ 2 by bv_omega),if_neg (show j ≠ 0 by bv_omega)]
  refine ⟨op54ffffa1 y,?_,?_⟩
  · have run := r.append (r1.append (r2.append r3))
    simp only [observe,a0,h.src,h.dst] at run
    exact run
  · generalize hy : y = yy at branch py copied dst src kept limit ⊢
    have sp : yy.sp = a.b.fp os.profile := hy ▸ (show y.sp = _ from h.sp)
    have vec : yy.vregs = s.vregs := hy ▸ (show y.vregs = _ from h.vector)
    have jump (pc : Address) (eq : pc = (buffers a).entry + BitVec.ofNat 64
        (moveBase k + (if i+1 = xs.length then 20 else 4))) :
        Moving a k ptr xs off s {yy with pc := pc} (i+1) :=
      ⟨⟨eq,py.live,py.frame⟩,copied,dst,src,limit,sp,vec,kept⟩
    unfold op54ffffa1
    rw [branch]
    split
    next yes =>
        have ne := of_decide_eq_true yes
        apply jump
        rw [if_neg ne,py.pc,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc,BitVec.ofNat_add]
        rfl
    next no =>
        have eq : i+1 = xs.length := by simpa using no
        apply jump
        rw [if_pos eq,py.pc,BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_add]

theorem finishMove (h : Moving a k ptr xs off s t xs.length) (_e : Loaded l a) :
    ∃ u, Runs a (walkLog ptr a.b k off xs.length 0) t u ∧
      Copied a k ptr xs off s u := by
  have p := h.pc
  rw [if_pos rfl] at p
  exact ⟨t,.nil _,p,h.data,h.dst,h.sp,h.vector,h.kept⟩

end Quic.TPWrite.ARM64
