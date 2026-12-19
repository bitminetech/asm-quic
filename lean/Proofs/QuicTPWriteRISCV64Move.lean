import Proofs.QuicTPWriteRISCV64MoveAdvance

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {i off : Nat}

def singleLog (b : Buffers) (k : Fin 8) (x y : Address) : List Event :=
  [⟨address b.entry (moveBase k + 2),fetchWidth (address b.entry (moveBase k + 2)) (moveBase k + 2),[(.read,y,1)]⟩,
   ⟨address b.entry (moveBase k + 6),fetchWidth (address b.entry (moveBase k + 6)) (moveBase k + 6),[(.write,x,1)]⟩]

theorem single (e : Loaded l a) (p : At (a := a) l s (moveBase k + 2))
    {x y n : Address} (q : Three s x y n)
    (read : reads .linuxRV a.b y 1) (write : a.b.arena.Contains x) :
    ∃ t, Runs a (singleLog a.b k x y) s t ∧ At (a := a) l t (moveBase k + 10) ∧
      Three t x y n ∧ Steady s t ∧ ByteWrite (bytes a s) (bytes a t) x (bytes a s y.toNat) := by
  let val := bytes a s y.toNat
  obtain ⟨rr,pu⟩ := one_load1 e p (moveSite2 k).1 (src := 11) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) y q.src 0 (moveEnc2 k) y (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,read⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [readByte] at rr pu
  rw [(moveSite2 k).2] at pu
  let u := regStep l.actualEntry (moveBase k + 2) s 13 (val.toBitVec.zeroExtend 64)
  change At (a := a) l u (moveBase k + 6) at pu
  have data : HasWord u 13 (val.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have qu : Three u x y n := q.move (by decide)
  have st : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  obtain ⟨rw0,pt⟩ := one_store1 e pu (moveSite6 k).1 (base := 10) (src := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) x _ x qu.dst data 0 (moveEnc6 k)
    (BitVec.add_zero _) (bytePermit a x write) (Nat.mod_one _)
  have trim : (val.toBitVec.zeroExtend 64).setWidth (8*1) = val.toBitVec := by simp
  rw [trim] at rw0 pt
  rw [(moveSite6 k).2] at pt
  have run := rr.append rw0
  rw [atMove2,atMove6,q.see11,reg10 qu.dst] at run
  refine ⟨_,?_,pt,qu.store,st.store,?_⟩
  · rw [singleLog,e.located.entry]
    exact run
  · have h := byteStore e u (moveBase k + 6) write val
    have mem : bytes a u = bytes a s := moveMem a s _ _ _ _
    rw [mem] at h
    exact h

theorem move (e : Loaded l a) (h : Moving l a k ptr xs off s t i) (hi : i < xs.length) :
    ∃ u, Runs a (walkStep ptr a.b k off i) t u ∧ Moving l a k ptr xs off s u (i+1) := by
  have fit := h.data.fit
  have pc := h.pc
  rw [if_neg (Nat.ne_of_lt hi)] at pc
  have read : reads .linuxRV a.b (source ptr i) 1 :=
    (h.data.wire.scope i hi).elim Or.inl (fun hit => .inr (.inr (.inr hit)))
  obtain ⟨w,r1,p1,q1,f1,write⟩ := single e pc ⟨h.dst,h.src,h.limit⟩ read
    (e.geometry.packetByte (by omega))
  obtain ⟨z,r2,p2,q2,f2,m2⟩ := byteAdvance e p1 q1
  have hd : BitVec.ofNat 64 (xs.length - i) - 1 = BitVec.ofNat 64 (xs.length - (i+1)) := by
    rw [show xs.length - i = xs.length - (i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)
  have iff : BitVec.ofNat 64 (xs.length - (i+1)) = 0 ↔ i+1 = xs.length := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat]
    change _ % _ = 0 ↔ _
    omega
  rw [hd] at p2 q2
  simp only [iff] at p2
  have st := f1.chain f2
  refine ⟨z,r1.append r2,p2,?_,?_,?_,q2.left,st.sp h.sp,fun j hj => (st j hj).trans (h.kept j hj)⟩
  · rw [m2]
    exact h.data.step e.geometry hi write
  · have d := q2.dst
    rw [show dest a.b (off + i) + 1 = dest a.b (off + (i+1)) from dest_add _ _ 1] at d
    exact d
  · have d := q2.src
    rw [source_add] at d
    exact d

theorem finishMove (h : Moving l a k ptr xs off s t xs.length) (_e : Loaded l a) :
    ∃ u, Runs a (walkLog ptr a.b k off xs.length 0) t u ∧
      Copied l a k ptr xs off s u := by
  have p := h.pc
  rw [if_pos rfl] at p
  exact ⟨t,⟨.nil _,fun _ h => h⟩,p,h.data,h.dst,h.sp,h.kept⟩

end Quic.TPWrite.RISCV64
