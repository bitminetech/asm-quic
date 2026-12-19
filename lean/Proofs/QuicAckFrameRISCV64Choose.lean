import Proofs.QuicAckFrameRISCV64Wide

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


variable {off : Nat} {x y n : Address}

def checkLog (b : Buffers) (k : Fin 6) : List Event :=
  [⟨address b.entry (putBegin k + 38),fetchWidth (address b.entry (putBegin k + 38)) (putBegin k + 38),[]⟩]

theorem short (e : Loaded l a) (p : At (a := a) l s (putBegin k + 38))
    (q : Three s x y n) (eight : HasWord s 14 8) (lt : n.toNat < 8) :
    ∃ t, Runs a (checkLog a.b k) s t ∧ At (a := a) l t (putBegin k + 54) ∧
      Three t x y n ∧ Steady s t ∧ bytes a t = bytes a s := by
  have cut := one_bltu e p (lhs := 12) (rhs := 14) (moveSite38 k).1 16 n 8
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) q.left eight
    (moveEnc38 k) (moveTo38 k _) (moveEven38 k)
  change n.toNat < (8 : Address).toNat at lt
  simp only [decide_eq_true_eq,if_pos lt] at cut
  obtain ⟨r,h⟩ := cut
  rw [atMove38] at r
  rw [checkLog,e.located.entry]
  exact ⟨_,r,h,q.jump,(Steady.refl s).jump,jumpMem _ _ _ _ _⟩

theorem enough (e : Loaded l a) (p : At (a := a) l s (putBegin k + 38))
    (q : Three s x y 8) (eight : HasWord s 14 8) :
    ∃ t, Runs a (checkLog a.b k) s t ∧ At (a := a) l t (putBegin k + 42) ∧
      Three t x y 8 ∧ Steady s t ∧ HasWord t 14 8 ∧ bytes a t = bytes a s := by
  have cut := one_bltu e p (lhs := 12) (rhs := 14) (moveSite38 k).1 16 8 8
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) q.left eight
    (moveEnc38 k) (moveTo38 k _) (moveEven38 k)
  simp only [decide_eq_true_eq,if_neg (Nat.lt_irrefl _),(moveSite38 k).2] at cut
  obtain ⟨r,h⟩ := cut
  rw [atMove38] at r
  rw [checkLog,e.located.entry]
  exact ⟨_,r,h,q.skip,(Steady.refl s).skip,eight.skip,skipMem _ _ _ _⟩

def fullLog (b : Buffers) (k : Fin 6) (off : Nat) : List Event :=
  checkLog b k ++ wideLog b k off ++ wordAdvanceLog b k ++ checkLog b k ++ walkLog .linuxRV b k off 8 0

theorem full (e : Loaded l a) (p : At (a := a) l s (putBegin k + 38))
    (q : Three s (dest a.b off) (a.b.wire .linuxRV) 8) (eight : HasWord s 14 8)
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (align : (dest a.b off).toNat % 8 = 0)
    (wire : ContainsWire .linuxRV a.b (bytes a s) v) (fit : off + (Varint.encodeList v).length ≤ 1184)
    (width : (Varint.encodeList v).length = 8) :
    ∃ t, Runs a (fullLog a.b k off) s t ∧ Copied l a k v off s t := by
  obtain ⟨u,r1,p1,q1,f1,c1,m1⟩ := enough e p q eight
  obtain ⟨w,r2,p2,q2,f2,c2,data⟩ := wide e p1 q1 align (v := v) (by rw [m1];exact wire) fit width
  obtain ⟨z,r3,p3,q3,f3,c3,m3⟩ := wordAdvance e p2 q2
  change Three z _ _ 0 at q3
  obtain ⟨b,r4,p4,q4,f4,m4⟩ := short e p3 q3 (c3 (c2 c1)) (by decide)
  obtain ⟨t,r5,p5,f5,m5,dst⟩ := endTest (i := 8) (off := off) e p4 q4.left
  have st := (((f1.chain f2).chain f3).chain f4).chain f5
  refine ⟨t,(((r1.append r2).append r3).append r4).append r5,p5,?_,?_,st.sp sp,st⟩
  · rw [m5,m4,m3]
    rw [m1] at data
    exact data
  · rw [width,← dest_add]
    exact dst _ q4.dst

theorem fromByte (e : Loaded l a) (p : At (a := a) l s (putBegin k + 54))
    (q : Three s (dest a.b off) (a.b.wire .linuxRV) (BitVec.ofNat 64 (Varint.encodeList v).length))
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (wire : ContainsWire .linuxRV a.b (bytes a s) v)
    (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Runs a (walkLog .linuxRV a.b k off 0 (Varint.encodeList v).length) s t ∧ Copied l a k v off s t := by
  have src : source .linuxRV a.b 0 = a.b.wire .linuxRV := BitVec.add_zero _
  refine walk e _ ?_ (Nat.zero_add _)
  exact ⟨p,Copying.start wire fit,q.dst,by rw [src];exact q.src,q.left,sp,Steady.refl _⟩

theorem Copied.changeStart {u : RAMMachine} (c : Copied l a k v off s t)
    (f : Steady u s) (mem : bytes a s = bytes a u) : Copied l a k v off u t := by
  refine ⟨c.pc,?_,c.dst,c.sp,f.chain c.kept⟩
  rw [← mem]
  exact c.data

def chooseLog (b : Buffers) (k : Fin 6) (off n : Nat) : List Event :=
  if n = 8 then fullLog b k off
  else checkLog b k ++ walkLog .linuxRV b k off 0 n

theorem chooseWidth (e : Loaded l a) (p : At (a := a) l s (putBegin k + 38))
    (q : Three s (dest a.b off) (a.b.wire .linuxRV) (BitVec.ofNat 64 (Varint.encodeList v).length))
    (eight : HasWord s 14 8) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (align : (dest a.b off).toNat % 8 = 0) (wire : ContainsWire .linuxRV a.b (bytes a s) v)
    (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Runs a (chooseLog a.b k off (Varint.encodeList v).length) s t ∧ Copied l a k v off s t := by
  unfold chooseLog
  split
  next w =>
    rw [w] at q
    exact full e p q eight sp align wire fit w
  next w =>
    have lt : (BitVec.ofNat 64 (Varint.encodeList v).length).toNat < 8 := by
      have := length_le v
      rw [BitVec.toNat_ofNat]
      omega
    obtain ⟨u,r,p',q',st,mem⟩ := short e p q eight lt
    obtain ⟨t,d,c⟩ := fromByte e p' q' (st.sp sp) (by rw [mem];exact wire) fit
    exact ⟨t,r.append d,c.changeStart st mem⟩

end Quic.AckFrame.RISCV64
