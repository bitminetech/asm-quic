import Proofs.QuicDerTimeRISCV64Year

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def zoneAddr (b : Buffers) (x : Input) := b.cursor + BitVec.ofNat 64 (x.content.length-1)

theorem zone_eq (b : Buffers) (x : Input) (h : 0 < x.content.length) :
    b.cursor + BitVec.ofNat 64 x.content.length + (-1) = zoneAddr b x := by
  unfold zoneAddr
  have e : x.content.length = x.content.length - 1 + 1 := by omega
  conv => lhs; rw [e,BitVec.ofNat_add]
  bv_omega

theorem last_test (z : BitVec 8) : (some (UInt8.ofBitVec z) ≠ some 90) ↔ z ≠ 90#8 := by
  rw [ne_eq,ne_eq,Option.some.injEq]
  exact not_congr ⟨fun h => congrArg UInt8.toBitVec h,fun h => congrArg UInt8.ofBitVec h⟩

theorem zoneTest (z : BitVec 8) : (z.zeroExtend 64 ≠ 90#64) ↔ z ≠ 90#8 := by
  bv_omega

open Quic.HeapFree.RISCV64 (Condition)

structure CheckedZone (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  active : Live a s off
  pos : HasWord s 9 a.b.cursor
  tag : HasWord s 21 (BitVec.ofNat 64 a.input.tag.toNat)
  width : HasWord s 18 (BitVec.ofNat 64 n)

def zoneLog (b : Buffers) (x : Input) : List Event :=
  [⟨b.entry + 80,4,[]⟩,
   ⟨b.entry + 84,4,[(.read,zoneAddr b x,1)]⟩,
   ⟨b.entry + 88,4,[]⟩,
   ⟨b.entry + 92,4,[]⟩]

theorem checkZone {n : Nat} (e : Loaded load a) (pos : 0 < a.input.content.length)
    (c : SizedYear a s n) :
    ∃ t, Runs a (zoneLog a.b a.input) s t ∧
      CheckedZone a t n (if a.input.content.getLast? ≠ some 90 then 440 else 96) := by
  have h := c.testing
  have live := h.active
  have last := e.source.lastByte e.geometry live.bank.view pos
  have fit := e.source.lastInside e.geometry pos
  let addr := zoneAddr a.b a.input
  change a.input.content.getLast? = some ((bytes a s) addr.toNat) at last
  have val : bytes a s addr.toNat = UInt8.ofBitVec (mappedRead a.physical s addr) := by
    unfold bytes mappedBytesView
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,if_pos addr.isLt]
  rw [val] at last
  have p : At (a := a) load s 80 := ⟨by rw [←e.link.current];exact live.pc,live.frame.1⟩
  obtain ⟨r0,p1⟩ := one_add e p (by decide) (lhs := 9) (rhs := 6) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.pos h.len rfl
  let stop := a.b.cursor + BitVec.ofNat 64 a.input.content.length
  let u1 := regStep load.actualEntry 80 s 5 stop
  change At (a := a) load u1 84 at p1
  have ptr : HasWord u1 5 stop := word_set (validReg _ (by decide)) _
  have see : reg u1 .x5 = stop := by
    change u1.regs.get? .x5 = some stop at ptr
    simp [reg,ptr]
  have sub : stop - 1 = addr := by rw [BitVec.sub_eq_add_neg];exact zone_eq _ _ pos
  obtain ⟨r1,p2⟩ := one_load1 e p1 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr (-1) rfl
    addr (zone_eq _ _ pos) ⟨.inl rfl,Nat.mod_one _,.inr (.inl fit)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let data := (mappedRead a.physical s addr).zeroExtend 64
  let u2 := regStep load.actualEntry 84 u1 5 data
  change At (a := a) load u2 88 at p2
  obtain ⟨r2,p3⟩ := one_addi e p2 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 90 rfl
  let u3 := regStep load.actualEntry 88 u2 6 90
  change At (a := a) load u3 92 at p3
  have left : HasWord u3 5 data := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  have right : HasWord u3 6 90#64 := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e p3 (by decide) (lhs := 5) (rhs := 6) (target := 440)
    .ne 348 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    left right rfl (pc_relative _ _ rfl) (by decide)
  have eq : (data ≠ 90#64) ↔ a.input.content.getLast? ≠ some 90 := by
    rw [last,last_test]
    exact zoneTest _
  simp only [Condition.holds,eq,decide_eq_true_eq] at q f
  have path := r0.append (r1.append (r2.append q))
  simp only [observe,e.width,List.cons_append,List.nil_append,see,sub] at path
  have full : Runs a (zoneLog a.b a.input) s (if a.input.content.getLast? ≠ some 90 then
      jumpStep load.actualEntry 92 u3 (address load.actualEntry 440) else skipStep load.actualEntry 92 u3) := by
    unfold zoneLog
    rw [e.link.current]
    exact path
  by_cases take : a.input.content.getLast? ≠ some 90
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨?_,live.frame.mem f.frame rfl,?_,live.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps ((((live.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((live.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((h.pos).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((h.tag).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((c.width).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨?_,live.frame.mem f.frame rfl,?_,live.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps ((((live.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((live.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((h.pos).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((h.tag).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((c.width).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)

end Quic.DerTime.RISCV64
