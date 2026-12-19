import Proofs.QuicTPReadRISCV64TokenEdge

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

theorem tokenDecrement (hi : i < 16) :
    BitVec.ofNat 64 (16 - i) + sign_extend (m := 64) (-1 : BitVec 12) = BitVec.ofNat 64 (16 - (i+1)) := by
  have dec : ∀ n : Fin 16, BitVec.ofNat 64 (16 - n.val) + sign_extend (m := 64) (-1 : BitVec 12) =
      BitVec.ofNat 64 (16 - (n.val+1)) := by decide +kernel
  exact dec ⟨i,hi⟩

theorem tokenAdvance (e : Loaded l a) (hi : i < 16) (h : ByteStored l a s cur last wire v q i) :
    ∃ t, Path engine .linuxRV a.b ((tokenByteLog a.b cur i).drop 3) s t ∧
      ByteTokenAt l a t cur last wire v q (i+1) := by
  have p0 := h.mark.pc
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 10) (dst := 10) (by decide +kernel)
    (tokenMoveDecode19 s (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.dst 1 rfl
  rw [cidAdvance] at p1 r0
  let u := regStep l.actualEntry 698 s 10 (relativeAddress (tokenBase .linuxRV a.b) (i+1))
  change At (a := a) l u 700 at p1
  have src : HasWord u 11 (relativeAddress cur i) := h.src.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 11) (dst := 11) (by decide +kernel)
    (tokenMoveDecode20 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ src 1 rfl
  rw [cidAdvance] at p2 r1
  let w := regStep l.actualEntry 700 u 11 (relativeAddress cur (i+1))
  change At (a := a) l w 702 at p2
  have num : HasWord w 12 (BitVec.ofNat 64 (16 - i)) :=
    (h.count.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 12) (dst := 12) (by decide +kernel)
    (tokenMoveDecode21 w (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ num (-1) rfl
  rw [tokenDecrement hi] at p3 r2
  let y := regStep l.actualEntry 702 w 12 (BitVec.ofNat 64 (16 - (i+1)))
  change At (a := a) l y 704 at p3
  obtain ⟨r3,p4⟩ := one_jal e p3 (dest := 688) (by decide +kernel)
    (tokenMoveDecode22 y (e.controls _ p3.frame).2.1) (-16) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 704 y (address l.actualEntry 688)
  have log : [observe (address l.actualEntry 698) 698 s,observe (address l.actualEntry 700) 700 u,
      observe (address l.actualEntry 702) 702 w,observe (address l.actualEntry 704) 704 y] =
      (tokenByteLog a.b cur i).drop 3 := by rw [← e.located.entry];rfl
  have next : HasWord y 12 (BitVec.ofNat 64 (16 - (i+1))) := word_set (validReg _ (by decide)) _
  have source : HasWord w 11 (relativeAddress cur (i+1)) := word_set (validReg _ (by decide)) _
  have target : HasWord u 10 (relativeAddress (tokenBase .linuxRV a.b) (i+1)) :=
    word_set (validReg _ (by decide)) _
  refine ⟨t,?_,⟨p4,?_,?_,?_,?_,?_,h.mark.mem⟩,?_,(source.regKeep (by decide)).jump,
    ((target.regKeep (by decide)).regKeep (by decide)).jump,next.jump,h.filled⟩
  · rw [← log];exact r0.path.append (r1.path.append (r2.path.append r3.path))
  all_goals apply HasWord.jump;iterate 3 apply HasWord.regKeep _ (by decide)
  all_goals first | exact h.mark.sp | exact h.mark.conn | exact h.mark.cursor | exact h.mark.stop | exact h.mark.seen | exact h.finish

theorem tokenByteRound (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a a.initial) cur last v) (sz : v.length = 16)
    (fresh : 2 ∉ q.seen) (hi : i < 16) (h : ByteTokenAt l a s cur last wire v q i) :
    ∃ t, Route engine .linuxRV a.b c ((tokenByteLog a.b cur i).map Observation.step) s t ∧
      ByteTokenAt l a t cur last wire v q (i+1) := by
  obtain ⟨u,head,stored⟩ := tokenLoadStore e seg sz fresh hi h
  obtain ⟨t,tail,done⟩ := tokenAdvance e hi stored
  have path := head.append tail
  rw [List.take_append_drop] at path
  exact ⟨t,.block path (tokenByteScope e seg sz (by omega)),done⟩

end Quic.TPRead.RISCV64
