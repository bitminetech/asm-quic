import Proofs.QuicAckFrameARM64Byte

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint.encodeList)

variable {off i : Nat}

structure Moving (a : Invocation os) (k : Fin 6) (v : Varint)
    (off : Nat) (s t : State) (i : Nat) : Prop where
  pc : At a t (putBegin k + (if i = (Varint.encodeList v).length then 72 else 56))
  data : Copying os.profile a.b (bytes s.mem) (bytes t.mem) off v i
  dst : reg t 0 = dest a.b (off + i)
  src : reg t 1 = source os.profile a.b i
  limit : reg t 3 = dest a.b (off+(Varint.encodeList v).length)
  sp : t.sp = a.b.fp os.profile
  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

def walkStep (p : Profile) (b : Buffers) (k : Fin 6) (off i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (putBegin k + 56),4,[(.read,source p b i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 60),4,[(.write,dest b (off + i),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 64),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (putBegin k + 68),4,[]⟩]

def walkLog (p : Profile) (b : Buffers) (k : Fin 6) (off i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => walkStep p b k off i ++ walkLog p b k off (i+1) n


structure Copied (a : Invocation os) (k : Fin 6) (v : Varint)
    (off : Nat) (s t : State) : Prop where
  pc : At a t (putBegin k + 72)
  data : Copying os.profile a.b (bytes s.mem) (bytes t.mem) off v (Varint.encodeList v).length
  dst : reg t 0 = dest a.b (off+(Varint.encodeList v).length)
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


theorem dest_inj (b : Buffers) {off i j : Nat} (a : i ≤ 8) (d : j ≤ 8) :
    dest b (off + i) = dest b (off + j) ↔ i = j := by
  rw [← dest_add,← dest_add]
  refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
  have cancel (a b c : Address) (eq : a+b = a+c) : b = c := by bv_omega
  have val := congrArg BitVec.toNat (cancel _ _ _ eq)
  simp only [BitVec.toNat_ofNat] at val
  omega

theorem move (e : Loaded l a) (h : Moving a k v off s t i)
    (hi : i < (Varint.encodeList v).length) :
    ∃ u, Runs a (walkStep os.profile a.b k off i) t u ∧ Moving a k v off s u (i+1) := by
  have g := e.geometry
  have le := length_le v
  have hp := h.pc
  rw [if_neg (Nat.ne_of_lt hi)] at hp
  have read : (a.b.stack os.profile).Contains (reg t 1) := by
    rw [h.src]
    exact g.sourceByte (by omega)
  have write : a.b.arena.Contains (reg t 0) := by
    rw [h.dst]
    exact g.packetByte (by have := h.data.fit;omega)
  let u := op38401424 t
  let w := op38001404 u
  let y := opeb03001f w
  have r := putAt56 e hp (Framed.read e hp.frame _ _ (.inr (.inr (.inr ⟨read.1,read.2⟩))))
  have pu : At a u (putBegin k + 60) := by
    refine ⟨?_,hp.live,hp.frame⟩
    change t.pc + BitVec.ofNat 64 4 = _
    rw [hp.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have a0 : reg u 0 = reg t 0 := rfl
  have r1 := putAt60 e pu (Framed.write e pu.frame _ _ (.inr (.inl ⟨write.1,write.2⟩)))
  have pw : At a w (putBegin k + 64) := by
    refine ⟨?_,pu.live,Framed.extend pu.frame (byteFrame _ write _)⟩
    change u.pc + BitVec.ofNat 64 4 = _
    rw [pu.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r2 := putAt64 e pw
  have py : At a y (putBegin k + 68) := by
    refine ⟨?_,pw.live,pw.frame⟩
    change w.pc + BitVec.ofNat 64 4 = _
    rw [pw.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r3 := putAt68 e py
  have dst : reg y 0 = dest a.b (off + (i+1)) := by
    change reg t 0 + 1 = _
    rw [h.dst]
    exact dest_add a.b (off+i) 1
  have src : reg y 1 = source os.profile a.b (i+1) := by
    change reg t 1 + 1 = _
    rw [h.src,source_add]
  have same : reg y 3 = reg t 3 := rfl
  have branch : ConditionHolds .NE y.pstate = decide (i+1 ≠ (Varint.encodeList v).length) := by
    change ConditionHolds .NE (AddWithCarry64 (reg y 0) (~~~(reg y 3)) true).2 = _
    rw [cmpNE,dst,same,h.limit]
    simp only [Ne,dest_inj _ (by omega : i+1 ≤ 8) le]
  have copied : Copying os.profile a.b (bytes s.mem) (bytes y.mem) off v (i+1) := by
    apply h.data.step g hi
    have val : bytes t.mem (reg t 1).toNat = UInt8.ofBitVec (t.mem.read8 (reg t 1)) :=
      Quic.StreamAdvance.ARM64.bytes_address _ _
    rw [← h.dst,← h.src,val]
    have val4 : (reg u 4).setWidth 8 = t.mem.read8 (reg t 1) := by
      change ((t.mem.read8 (reg t 1)).setWidth 64).setWidth 8 = _
      simp
    change ByteWrite _ (bytes (t.mem.write8 (reg t 0) ((reg u 4).setWidth 8))) _ _
    rw [val4]
    exact byteWrite t.mem (reg t 0) _
  have kept (j : BitVec 5) (high : 18 ≤ j.toNat) (lt : j.toNat < 30) : y.regs.read j = s.regs.read j := by
    refine Eq.trans ?_ (h.kept j high lt)
    change (((t.regs.write 1 _).write 4 _).write 0 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 1 by bv_omega),
      if_neg (show j ≠ 4 by bv_omega),if_neg (show j ≠ 0 by bv_omega)]
  refine ⟨op54ffffa1 y,?_,?_⟩
  · have run := r.append (r1.append (r2.append r3))
    simp only [observe,a0,h.src,h.dst] at run
    exact run
  · generalize hy : y = yy at branch py copied dst src kept ⊢
    have limit : reg yy 3 = dest a.b (off+(Varint.encodeList v).length) := hy ▸ same.trans h.limit
    have sp : yy.sp = a.b.fp os.profile := hy ▸ (show y.sp = _ from h.sp)
    have vec : yy.vregs = s.vregs := hy ▸ (show y.vregs = _ from h.vector)
    have jump (pc : Address) (eq : pc = (buffers a).entry + BitVec.ofNat 64
        (putBegin k + (if i+1 = (Varint.encodeList v).length then 72 else 56))) :
        Moving a k v off s {yy with pc := pc} (i+1) :=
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
        have eq : i+1 = (Varint.encodeList v).length := by simpa using no
        apply jump
        rw [if_pos eq,py.pc,BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 by rfl,← BitVec.ofNat_add]

theorem finishMove (h : Moving a k v off s t (Varint.encodeList v).length) (_e : Loaded l a) :
    ∃ u, Runs a (walkLog os.profile a.b k off (Varint.encodeList v).length 0) t u ∧
      Copied a k v off s u := by
  have p := h.pc
  rw [if_pos rfl] at p
  exact ⟨t,.nil _,p,h.data,h.dst,h.sp,h.vector,h.kept⟩

end Quic.AckFrame.ARM64
