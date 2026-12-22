import Proofs.QuicHandshakeKeysRISCV64ExtractCall
import Proofs.QuicHandshakeKeysRISCV64ExpandCall
import Proofs.QuicHandshakeKeysRISCV64Jump
noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



private theorem expandPart4 (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 106) :
    ∃ u, Path base t [quiet base 106,quiet base 110,quiet base 114,quiet base 118] u ∧ u.mem = t.mem ∧
      Resident p base s u ∧ At p base s u 120 ∧
      HasWord u 10 (tls s+88) ∧
      HasWord u 11 (base+14416) ∧
      HasWord u 12 (7) := by
  let t1 := set t (offset base 110) 10 (tls s+88)
  have src0 : HasWord t 18 (tls s) := by
    exact h.block
  obtain ⟨p1,a1⟩ := pos.addi e src0 (.inr (valid 18 (by decide))) 10 (valid 10 (by decide)) 88 site106
  have val0 : (tls s : Address) + sign_extend (m:=64) (88 : BitVec 12) = (tls s+88 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val0] at p1 a1
  let t2 := set t1 (offset base 114) 11 (offset base 110 + 12288)
  obtain ⟨p2,a2⟩ := a1.upper e site110
  let t3 := set t2 (offset base 118) 11 (base+14416)
  have src2 : HasWord t2 11 (offset base 110 + 12288) := by
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p3,a3⟩ := a2.addi e src2 (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) 2018 site114
  have val2 : (offset base 110 + 12288 : Address) + sign_extend (m:=64) (2018 : BitVec 12) = (base+14416 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val2] at p3 a3
  let t4 := set t3 (offset base 120) 12 (7)
  obtain ⟨p4,a4⟩ := a3.addi e (zero t3) (.inl rfl) 12 (valid 12 (by decide)) 7 site118
  have val3 : (0 : Address) + sign_extend (m:=64) (7 : BitVec 12) = (7 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val3] at p4 a4
  have resident : Resident p base s t4 := by
    refine h.move rfl ?_ ?_ ?_ ?_ a4.frame
    · iterate 4 refine HasWord.keep ?_ (by decide)
      exact h.sp
    · iterate 4 refine HasWord.keep ?_ (by decide)
      exact h.owner
    · iterate 4 refine HasWord.keep ?_ (by decide)
      exact h.block
    · unfold t4 t3 t2 t1 set stage
      repeat apply Native.initialized_put
      exact h.init
  refine ⟨t4,p1.trans (p2.trans (p3.trans (p4))),rfl,resident,a4,?_,?_,?_⟩
  · iterate 3 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · exact wrote _ _ _ _ (by decide)

private theorem expandPart7 (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 120)
    (r10 : HasWord t 10 (tls s+88))
    (r11 : HasWord t 11 (base+14416))
    (r12 : HasWord t 12 (7)) :
    ∃ u, Path base t [quiet base 120,quiet base 124,quiet base 128] u ∧ u.mem = t.mem ∧
      Resident p base s u ∧ At p base s u 132 ∧
      HasWord u 10 (tls s+88) ∧
      HasWord u 11 (base+14416) ∧
      HasWord u 12 (7) ∧
      HasWord u 13 (base+14272) ∧
      HasWord u 14 (32) := by
  let t5 := set t (offset base 124) 13 (offset base 120 + 12288)
  obtain ⟨p5,a5⟩ := pos.upper13 e site120
  let t6 := set t5 (offset base 128) 13 (base+14272)
  have src5 : HasWord t5 13 (offset base 120 + 12288) := by
    exact wrote _ _ _ _ (by decide)
  obtain ⟨p6,a6⟩ := a5.addi e src5 (.inr (valid 13 (by decide))) 13 (valid 13 (by decide)) 1864 site124
  have val5 : (offset base 120 + 12288 : Address) + sign_extend (m:=64) (1864 : BitVec 12) = (base+14272 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val5] at p6 a6
  let t7 := set t6 (offset base 132) 14 (32)
  obtain ⟨p7,a7⟩ := a6.addi e (zero t6) (.inl rfl) 14 (valid 14 (by decide)) 32 site128
  have val6 : (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (32 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val6] at p7 a7
  have resident : Resident p base s t7 := by
    refine h.move rfl ?_ ?_ ?_ ?_ a7.frame
    · iterate 3 refine HasWord.keep ?_ (by decide)
      exact h.sp
    · iterate 3 refine HasWord.keep ?_ (by decide)
      exact h.owner
    · iterate 3 refine HasWord.keep ?_ (by decide)
      exact h.block
    · unfold t7 t6 t5 set stage
      repeat apply Native.initialized_put
      exact h.init
  refine ⟨t7,p5.trans (p6.trans (p7)),rfl,resident,a7,?_,?_,?_,?_,?_⟩
  · iterate 3 refine HasWord.keep ?_ (by decide)
    exact r10
  · iterate 3 refine HasWord.keep ?_ (by decide)
    exact r11
  · iterate 3 refine HasWord.keep ?_ (by decide)
    exact r12
  · iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · exact wrote _ _ _ _ (by decide)

private theorem expandPart9 (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 132)
    (r10 : HasWord t 10 (tls s+88))
    (r11 : HasWord t 11 (base+14416))
    (r12 : HasWord t 12 (7))
    (r13 : HasWord t 13 (base+14272))
    (r14 : HasWord t 14 (32)) :
    ∃ u, Path base t [quiet base 132,quiet base 136] u ∧ u.mem = t.mem ∧
      Resident p base s u ∧ At p base s u 140 ∧
      HasWord u 10 (tls s+88) ∧
      HasWord u 11 (base+14416) ∧
      HasWord u 12 (7) ∧
      HasWord u 13 (base+14272) ∧
      HasWord u 14 (32) ∧
      HasWord u 15 (32) ∧
      HasWord u 16 (tls s+184) := by
  let t8 := set t (offset base 136) 15 (32)
  obtain ⟨p8,a8⟩ := pos.addi e (zero t) (.inl rfl) 15 (valid 15 (by decide)) 32 site132
  have val7 : (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (32 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val7] at p8 a8
  let t9 := set t8 (offset base 140) 16 (tls s+184)
  have src8 : HasWord t8 18 (tls s) := by
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact h.block
  obtain ⟨p9,a9⟩ := a8.addi e src8 (.inr (valid 18 (by decide))) 16 (valid 16 (by decide)) 184 site136
  have val8 : (tls s : Address) + sign_extend (m:=64) (184 : BitVec 12) = (tls s+184 : Address) := by
    first | rfl | simp only [literal,buffer,Side.src,Side.slot,pointers,atByte,offset,BitVec.add_assoc] <;> rfl
  rw [val8] at p9 a9
  have resident : Resident p base s t9 := by
    refine h.move rfl ?_ ?_ ?_ ?_ a9.frame
    · iterate 2 refine HasWord.keep ?_ (by decide)
      exact h.sp
    · iterate 2 refine HasWord.keep ?_ (by decide)
      exact h.owner
    · iterate 2 refine HasWord.keep ?_ (by decide)
      exact h.block
    · unfold t9 t8 set stage
      repeat apply Native.initialized_put
      exact h.init
  refine ⟨t9,p8.trans (p9),rfl,resident,a9,?_,?_,?_,?_,?_,?_,?_⟩
  · iterate 2 refine HasWord.keep ?_ (by decide)
    exact r10
  · iterate 2 refine HasWord.keep ?_ (by decide)
    exact r11
  · iterate 2 refine HasWord.keep ?_ (by decide)
    exact r12
  · iterate 2 refine HasWord.keep ?_ (by decide)
    exact r13
  · iterate 2 refine HasWord.keep ?_ (by decide)
    exact r14
  · iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · exact wrote _ _ _ _ (by decide)

def expandLog (base : Address) := [quiet base 106,quiet base 110,quiet base 114,quiet base 118,quiet base 120,quiet base 124,quiet base 128,quiet base 132,quiet base 136,quiet base 140]

theorem expandPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 106) :
    ∃ u, Path base t (expandLog base) u ∧ u.mem = t.mem ∧ ReadyExpand p base s u 144 := by
  obtain ⟨t4,p4,m4,h4,a4,x10,x11,x12⟩ := expandPart4 e h pos
  obtain ⟨t7,p7,m7,h7,a7,y10,y11,y12,y13,y14⟩ := expandPart7 e h4 a4 x10 x11 x12
  obtain ⟨t9,p9,m9,h9,a9,z10,z11,z12,z13,z14,z15,z16⟩ := expandPart9 e h7 a7 y10 y11 y12 y13 y14
  have call := a9.invoke (alignedCalls e).2.2.2 e site140
    (by simp only [expandPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let u := invoked base (expandPC base) 144 t9
  have frame : Frame s u (writes p s) :=
    frame_put (frame_put (frame_put (stageFrame a9 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  have resident : Resident p base s u := by
    refine h9.move rfl (invokedWord h9.sp (by decide)) (invokedWord h9.owner (by decide))
      (invokedWord h9.block (by decide)) ?_ frame
    unfold u invoked stage
    repeat apply Native.initialized_put
    exact h9.init
  refine ⟨u,p4.trans (p7.trans (p9.trans call)),m9.trans (m7.trans m4),⟨resident,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),by decide,by decide⟩,
    read_put _ _ _,?_⟩
  have reg10 : u.regs.get? .x10 = some (tls s+88) := by
    change HasWord u 10 (tls s+88)
    exact invokedWord z10 (by decide)
  have reg11 : u.regs.get? .x11 = some (base+14416) := by
    change HasWord u 11 (base+14416)
    exact invokedWord z11 (by decide)
  have reg12 : u.regs.get? .x12 = some (7) := by
    change HasWord u 12 (7)
    exact invokedWord z12 (by decide)
  have reg13 : u.regs.get? .x13 = some (base+14272) := by
    change HasWord u 13 (base+14272)
    exact invokedWord z13 (by decide)
  have reg14 : u.regs.get? .x14 = some (32) := by
    change HasWord u 14 (32)
    exact invokedWord z14 (by decide)
  have reg15 : u.regs.get? .x15 = some (32) := by
    change HasWord u 15 (32)
    exact invokedWord z15 (by decide)
  have reg16 : u.regs.get? .x16 = some (tls s+184) := by
    change HasWord u 16 (tls s+184)
    exact invokedWord z16 (by decide)
  simp only [Quic.ExpandLabel.RISCV64.pointers,reg10,reg11,reg12,reg13,reg14,reg15,reg16,Option.getD_some]
  simp only [expandArgs,pointers,BitVec.add_assoc] <;> rfl

end Quic.HandshakeKeys.RISCV64
