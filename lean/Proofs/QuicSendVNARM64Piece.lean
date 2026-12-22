import Proofs.QuicSendVNARM64TestLoop
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


variable {src : Address} {pc n : Nat} {xs : List UInt8}

def pieceWordLog (base src dst : Address) (pc i : Nat) : List Event :=
  [⟨offset base (4*(pc+3)),4,[(.read,offset src i,8)]⟩,
   ⟨offset base (4*(pc+4)),4,[(.write,offset dst i,8)]⟩,plain base (pc+5),plain base (pc+6)]

theorem pieceWord (e : Entry os base s) (site : pc = 76 ∨ pc = 101)
    (g : Range s src (64+k) n) (source : Readable s.mem src n)
    (h : Moving base s t (pc+3) src k n i xs) (fit : i+8 ≤ n) :
    ∃ u, Path base t (pieceWordLog base src (offset (data s).slot (64+k)) pc i) u ∧
      Moving base s u (pc+1) src k n (i+8) xs := by
  have r := h.atSite
  have read : t.mem.canRead (reg t 1) 8 = true := by
    rw [h.srcReg];exact r.ready.stable.keep.readable _ _ (source i _ fit)
  have write : t.mem.canWrite (reg t 0) 8 = true := by
    rw [h.dstReg,plus];exact r.ready.permit e (by have := g.length;omega)
  have code := r.ready.stable.code e
  have p := one (s:=t) (k:=pc+3) code (by omega) r.pc r.live (at44 site) (op44_eq _ _ read)
  let v := op44 t
  have pc1 : v.pc = offset base (4*(pc+4)) := stepPC r.pc
  have p1 := one (s:=v) (k:=pc+4) code (by omega) pc1 r.live (at45 site) (op45_eq _ _ write)
  let w := op45 v
  have pc2 : w.pc = offset base (4*(pc+5)) := stepPC pc1
  have store := moveWord e g h fit
  have mem : w.mem = t.mem.write64 (reg t 0) (t.mem.read64 (reg t 1)) := by
    change t.mem.write64 (reg t 0) (((t.mem.read64 (reg t 1)).setWidth 64).setWidth 64) = _
    simp
  have ready : Ready s w.mem (changed s) := by rw [mem];exact store.1
  have code2 := ready.stable.code e
  have p2 := one (s:=w) (k:=pc+5) code2 (by omega) pc2 r.live (at46 site) (op46_eq _ _)
  let z := op46 w
  have pc3 : z.pc = offset base (4*(pc+6)) := stepPC pc2
  have p3 := one (s:=z) (k:=pc+6) code2 (by omega) pc3 r.live (at47 site) (op47_eq _ _)
  have path : Path base t (pieceWordLog base src (offset (data s).slot (64+k)) pc i) (op47 z) := by
    unfold pieceWordLog
    rw [← h.srcReg,← h.dstReg]
    rcases site with rfl|rfl <;> exact p.trans (p1.trans (p2.trans p3))
  refine ⟨_,path,⟨?_,r.live,r.sp,r.header,r.size,r.event,r.scratch,r.node,ready⟩,?_,?_,?_,h.slot,?_⟩
  · change z.pc+(-20) = _
    rw [pc3,show 4*(pc+6) = 4*(pc+1)+20 by omega,← plus]
    unfold offset;bv_omega
  · change reg t 1+8 = _
    rw [h.srcReg];exact plus _ _ 8
  · change reg t 0+8 = _
    rw [h.dstReg];exact plus _ _ 8
  · change reg t 2-8 = _
    rw [h.left,show n-i = n-(i+8)+8 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 8)
  · change Payload s w.mem _ _
    rw [mem];exact store.2

def pieceByteLog (base src dst : Address) (pc i : Nat) : List Event :=
  [⟨offset base (4*(pc+8)),4,[(.read,offset src i,1)]⟩,
   ⟨offset base (4*(pc+9)),4,[(.write,offset dst i,1)]⟩,plain base (pc+10),plain base (pc+11)]

theorem pieceByte (e : Entry os base s) (site : pc = 76 ∨ pc = 101)
    (g : Range s src (64+k) n) (source : Readable s.mem src n)
    (h : Moving base s t (pc+8) src k n i xs) (fit : i+1 ≤ n) :
    ∃ u, Path base t (pieceByteLog base src (offset (data s).slot (64+k)) pc i) u ∧
      Moving base s u (pc+7) src k n (i+1) xs := by
  have r := h.atSite
  have read : t.mem.canRead (reg t 1) 1 = true := by
    rw [h.srcReg];exact r.ready.stable.keep.readable _ _ (source i _ fit)
  have write : t.mem.canWrite (reg t 0) 1 = true := by
    rw [h.dstReg,plus];exact r.ready.permit e (by have := g.length;omega)
  have code := r.ready.stable.code e
  have p := one (s:=t) (k:=pc+8) code (by omega) r.pc r.live (at49 site) (op49_eq _ _ read)
  let v := op49 t
  have pc1 : v.pc = offset base (4*(pc+9)) := stepPC r.pc
  have p1 := one (s:=v) (k:=pc+9) code (by omega) pc1 r.live (at50 site) (op50_eq _ _ write)
  let w := op50 v
  have pc2 : w.pc = offset base (4*(pc+10)) := stepPC pc1
  have store := moveByte e g h fit
  have mem : w.mem = t.mem.write8 (reg t 0) (t.mem.read8 (reg t 1)) := by
    change t.mem.write8 (reg t 0) (((t.mem.read8 (reg t 1)).setWidth 64).setWidth 8) = _
    simp
  have ready : Ready s w.mem (changed s) := by rw [mem];exact store.1
  have code2 := ready.stable.code e
  have p2 := one (s:=w) (k:=pc+10) code2 (by omega) pc2 r.live (at51 site) (op51_eq _ _)
  let z := op51 w
  have pc3 : z.pc = offset base (4*(pc+11)) := stepPC pc2
  have p3 := one (s:=z) (k:=pc+11) code2 (by omega) pc3 r.live (at52 site) (op52_eq _ _)
  have path : Path base t (pieceByteLog base src (offset (data s).slot (64+k)) pc i) (op52 z) := by
    unfold pieceByteLog
    rw [← h.srcReg,← h.dstReg]
    rcases site with rfl|rfl <;> exact p.trans (p1.trans (p2.trans p3))
  refine ⟨_,path,⟨?_,r.live,r.sp,r.header,r.size,r.event,r.scratch,r.node,ready⟩,?_,?_,?_,h.slot,?_⟩
  · change z.pc+(-16) = _
    rw [pc3,show 4*(pc+11) = 4*(pc+7)+16 by omega,← plus]
    unfold offset;bv_omega
  · change reg t 1+1 = _
    rw [h.srcReg];exact plus _ _ 1
  · change reg t 0+1 = _
    rw [h.dstReg];exact plus _ _ 1
  · change reg t 2-1 = _
    rw [h.left,show n-i = n-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 1)
  · change Payload s w.mem _ _
    rw [mem];exact store.2

#print axioms pieceWord
#print axioms pieceByte
end Quic.SendVN.ARM64
