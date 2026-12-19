import Proofs.QuicAckFrameRISCV64Advance

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {i off : Nat}

theorem gate (e : Loaded l a) (p : At (a := a) l s (putBegin k + 54))
    {x y n : Address} (q : Three s x y n) (nz : n ≠ 0) :
    ∃ t, Runs a [⟨address a.b.entry (putBegin k + 54),
      fetchWidth (address a.b.entry (putBegin k + 54)) (putBegin k + 54),[]⟩] s t ∧
      At (a := a) l t (putBegin k + 56) ∧ Three t x y n ∧ Steady s t ∧ bytes a t = bytes a s := by
  have cut := one_branch e p (lhs := 12) (rhs := 0) (moveSite54 k).1 .eq 18 n 0
    (.inr (validReg _ (by decide))) (.inl rfl) q.left rfl (moveEnc54 k) (moveTo54 k _) (moveEven54 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz,(moveSite54 k).2] at cut
  obtain ⟨r,h⟩ := cut
  rw [atMove54] at r
  rw [e.located.entry]
  exact ⟨_,r,h,q.skip,(Steady.refl s).skip,skipMem _ _ _ _⟩

def singleLog (b : Buffers) (k : Fin 6) (x y : Address) : List Event :=
  [⟨address b.entry (putBegin k + 56),fetchWidth (address b.entry (putBegin k + 56)) (putBegin k + 56),[(.read,y,1)]⟩,
   ⟨address b.entry (putBegin k + 60),fetchWidth (address b.entry (putBegin k + 60)) (putBegin k + 60),[(.write,x,1)]⟩]

theorem single (e : Loaded l a) (p : At (a := a) l s (putBegin k + 56))
    {x y n : Address} (q : Three s x y n)
    (read : (a.b.stack .linuxRV).Contains y) (write : a.b.arena.Contains x) :
    ∃ t, Runs a (singleLog a.b k x y) s t ∧ At (a := a) l t (putBegin k + 64) ∧
      Three t x y n ∧ Steady s t ∧ ByteWrite (bytes a s) (bytes a t) x (bytes a s y.toNat) := by
  let val := bytes a s y.toNat
  obtain ⟨rr,pu⟩ := one_load1 e p (moveSite56 k).1 (src := 11) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) y q.src 0 (moveEnc56 k) y (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr (.inr ⟨read.1,read.2⟩))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [readByte] at rr pu
  rw [(moveSite56 k).2] at pu
  let u := regStep l.actualEntry (putBegin k + 56) s 15 (val.toBitVec.zeroExtend 64)
  change At (a := a) l u (putBegin k + 60) at pu
  have data : HasWord u 15 (val.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have qu : Three u x y n := q.move (by decide)
  have st : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  obtain ⟨rw0,pt⟩ := one_store1 e pu (moveSite60 k).1 (base := 10) (src := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) x _ x qu.dst data 0 (moveEnc60 k)
    (BitVec.add_zero _) (bytePermit a x write) (Nat.mod_one _)
  have trim : (val.toBitVec.zeroExtend 64).setWidth (8*1) = val.toBitVec := by simp
  rw [trim] at rw0 pt
  rw [(moveSite60 k).2] at pt
  have run := rr.append rw0
  rw [atMove56,atMove60,q.see11,reg10 qu.dst] at run
  refine ⟨_,?_,pt,qu.store,st.store,?_⟩
  · rw [singleLog,e.located.entry]
    exact run
  · have h := byteStore e u (putBegin k + 60) write val
    have mem : bytes a u = bytes a s := moveMem a s _ _ _ _
    rw [mem] at h
    exact h

theorem move (e : Loaded l a) (h : Moving l a k v off s t i) (hi : i < (Varint.encodeList v).length) :
    ∃ u, Runs a (walkStep .linuxRV a.b k off i) t u ∧ Moving l a k v off s u (i+1) := by
  have le := length_le v
  have fit := h.data.fit
  have nz : BitVec.ofNat 64 ((Varint.encodeList v).length - i) ≠ 0 := by
    intro eq
    have w := congrArg BitVec.toNat eq
    change ((Varint.encodeList v).length - i) % 2^64 = 0 at w
    omega
  obtain ⟨u,r0,p0,q0,f0,m0⟩ := gate e h.pc ⟨h.dst,h.src,h.limit⟩ nz
  obtain ⟨w,r1,p1,q1,f1,write⟩ := single e p0 q0 (e.geometry.sourceByte (by omega)) (e.geometry.packetByte (by omega))
  obtain ⟨z,r2,p2,q2,f2,m2⟩ := byteAdvance e p1 q1
  have st := (f0.chain f1).chain f2
  refine ⟨z,r0.append (r1.append r2),p2,?_,?_,?_,?_,st.sp h.sp,fun j hj => (st j hj).trans (h.kept j hj)⟩
  · rw [m2]
    rw [m0] at write
    exact h.data.step e.geometry hi write
  · have d := q2.dst
    rw [show dest a.b (off + i) + 1 = dest a.b (off + (i+1)) from dest_add _ _ 1] at d
    exact d
  · have d := q2.src
    rw [source_add] at d
    exact d
  · have d := q2.left
    have hd : (Varint.encodeList v).length - i = (Varint.encodeList v).length - (i+1)+1 := by omega
    rw [hd,BitVec.ofNat_add] at d
    rw [show BitVec.ofNat 64 1 = (1 : Address) by rfl,BitVec.add_sub_cancel] at d
    exact d

end Quic.AckFrame.RISCV64
