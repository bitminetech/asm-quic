import Proofs.QuicPacketBuildRISCV64Choose

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : VarField}


variable {off : Nat}

def checkAlign (x y : Address) := (x ||| y) &&& 7

theorem checkAlign_ok {x y : Address} (h : checkAlign x y = 0) : x.toNat % 8 = 0 := by
  have bit : (x.setWidth 3) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    have q := congrArg (fun w : Address => w.getLsbD i) h
    by_cases h : i < 3
    · have mask : (7#64).getLsbD i = true := by
        have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases cases with rfl|rfl|rfl <;> rfl
      simp [checkAlign,mask] at q
      simp [BitVec.getLsbD_setWidth,h,q.1]
    · simp [BitVec.getLsbD_setWidth,h]
  have nat := congrArg BitVec.toNat bit
  simpa [BitVec.toNat_setWidth] using nat

def enterLog (b : Buffers) (k : VarField) : List Event :=
  [⟨address b.entry (putBegin k + 18),fetchWidth (address b.entry (putBegin k + 18)) (putBegin k + 18),[]⟩,
   ⟨address b.entry (putBegin k + 22),fetchWidth (address b.entry (putBegin k + 22)) (putBegin k + 22),[(.read,localPtr .linuxRV b 32,8)]⟩,
   ⟨address b.entry (putBegin k + 24),fetchWidth (address b.entry (putBegin k + 24)) (putBegin k + 24),[]⟩,
   ⟨address b.entry (putBegin k + 26),fetchWidth (address b.entry (putBegin k + 26)) (putBegin k + 26),[(.read,VarField.out .linuxRV b,8)]⟩,
   ⟨address b.entry (putBegin k + 28),fetchWidth (address b.entry (putBegin k + 28)) (putBegin k + 28),[]⟩,
   ⟨address b.entry (putBegin k + 32),fetchWidth (address b.entry (putBegin k + 32)) (putBegin k + 32),[]⟩]


theorem enterCopy (e : Loaded l a) {m : Bytes} {xs : List (Nat × Address)} {n0 : Address}
    (h : PutResult l a m n0 (putSaved .linuxRV (a.b.atByte off) xs) k s) :
    ∃ t, Runs a (enterLog a.b k) s t ∧ At (a := a) l t (putBegin k + 34) ∧
      Three t (a.b.atByte off) (srcBase a.b) (BitVec.ofNat 64 (k.encoded a.b).length) ∧
      HasWord t 13 (checkAlign (a.b.atByte off) (srcBase a.b)) ∧ Steady s t ∧
      bytes a t = bytes a s := by
  have g := e.geometry
  have pos : At (a := a) l s (putBegin k+18) := by
    have atCall := h.active.atSite
    cases k <;> exact atCall
  have cur : a.b.fp .linuxRV + 144 = localPtr .linuxRV a.b 32 := rfl
  have out : a.b.fp .linuxRV + 128 = VarField.out .linuxRV a.b := rfl
  have wire : a.b.fp .linuxRV + 136 = srcBase a.b := rfl
  have cursor : wordAt (bytes a s) (localPtr .linuxRV a.b 32) = a.b.atByte off :=
    h.slots.value _ _ (.head _)
  have cHit := g.localInside (off := 32) (n := 8) (by decide) (by decide)
  have oHit := g.localInside (off := 16) (n := 8) (by decide) (by decide)
  have cut := one_branch e pos (lhs := 10) (rhs := 0) (moveSite18 k).1 (decodeMove18 e pos) .eq 4 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.zero rfl (moveEnc18 k) (moveTo18 k _) (moveEven18 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_true,if_true] at cut
  obtain ⟨r0,p1⟩ := cut
  let u1 := jumpStep l.actualEntry (putBegin k + 18) s (address l.actualEntry (putBegin k + 22))
  have f1 : Steady s u1 := (Steady.refl _).jump
  have m1 : bytes a u1 = bytes a s := jumpMem a s _ _ _
  have sp1 := f1.sp h.active.sp
  obtain ⟨r1,p2⟩ := one_load8 e p1 (moveSite22 k).1 (decodeMove22 e p1) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 144 (moveEnc22 k) _
    cur ⟨by decide,g.localAlign (off := 32) (by decide) (by decide),.inr (.inr (.inr cHit))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read1 := (mappedWord (subvalid g.stack cHit) m1).trans cursor
  rw [read1] at r1 p2
  let u2 := regStep l.actualEntry (putBegin k + 22) u1 10 (a.b.atByte off)
  rw [(moveSite22 k).2] at p2
  change At (a := a) l u2 (putBegin k + 24) at p2
  have h2 : HasWord u2 10 (a.b.atByte off) := word_set (validReg _ (by decide)) _
  have f2 : Steady s u2 := f1.move (by simp [ScratchRegister,xreg])
  have m2 : bytes a u2 = bytes a s := (moveMem a u1 _ _ _ _).trans m1
  have sp2 := f2.sp h.active.sp
  obtain ⟨r2,p3⟩ := one_addi e p2 (moveSite24 k).1 (decodeMove24 e p2) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ sp2 136 (moveEnc24 k)
  change a.b.fp .linuxRV + sign_extend (m := 64) (136 : BitVec 12) = srcBase a.b at wire
  rw [wire] at r2 p3
  let u3 := regStep l.actualEntry (putBegin k + 24) u2 11 (srcBase a.b)
  rw [(moveSite24 k).2] at p3
  change At (a := a) l u3 (putBegin k + 26) at p3
  have h3 : HasWord u3 11 (srcBase a.b) := word_set (validReg _ (by decide)) _
  have f3 : Steady s u3 := f2.move (by simp [ScratchRegister,xreg])
  have m3 : bytes a u3 = bytes a s := (moveMem a u2 _ _ _ _).trans m2
  have sp3 := f3.sp h.active.sp
  obtain ⟨r3,p4⟩ := one_load8 e p3 (moveSite26 k).1 (decodeMove26 e p3) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp3 128 (moveEnc26 k) _
    out ⟨by decide,VarField.outAlign g,.inr (.inr (.inr oHit))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read3 := (mappedWord (v := VarField.out .linuxRV a.b) (subvalid g.stack oHit) m3).trans h.current.size
  rw [read3] at r3 p4
  let u4 := regStep l.actualEntry (putBegin k + 26) u3 12 (BitVec.ofNat 64 (k.encoded a.b).length)
  rw [(moveSite26 k).2] at p4
  change At (a := a) l u4 (putBegin k + 28) at p4
  have h4 : HasWord u4 12 (BitVec.ofNat 64 (k.encoded a.b).length) := word_set (validReg _ (by decide)) _
  have f4 : Steady s u4 := f3.move (by simp [ScratchRegister,xreg])
  have m4 : bytes a u4 = bytes a s := (moveMem a u3 _ _ _ _).trans m3
  have q : Three u4 (a.b.atByte off) (srcBase a.b) (BitVec.ofNat 64 (k.encoded a.b).length) :=
    ⟨(h2.regKeep (by decide)).regKeep (by decide),h3.regKeep (by decide),h4⟩
  obtain ⟨r4,p5⟩ := one_or e p4 (moveSite28 k).1 (decodeMove28 e p4) (lhs := 10) (rhs := 11) (dst := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ q.dst q.src (moveEnc28 k)
  let u5 := regStep l.actualEntry (putBegin k + 28) u4 13 (a.b.atByte off ||| srcBase a.b)
  rw [(moveSite28 k).2] at p5
  change At (a := a) l u5 (putBegin k + 32) at p5
  have h5 : HasWord u5 13 (a.b.atByte off ||| srcBase a.b) := word_set (validReg _ (by decide)) _
  have f5 : Steady s u5 := f4.move (by simp [ScratchRegister,xreg])
  have m5 : bytes a u5 = bytes a s := (moveMem a u4 _ _ _ _).trans m4
  obtain ⟨r5,p6⟩ := one_andi e p5 (moveSite32 k).1 (decodeMove32 e p5) (src := 13) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ h5 7 (moveEnc32 k)
  let u6 := regStep l.actualEntry (putBegin k + 32) u5 13 (checkAlign (a.b.atByte off) (srcBase a.b))
  rw [(moveSite32 k).2] at p6
  change At (a := a) l u6 (putBegin k + 34) at p6
  have h6 : HasWord u6 13 (checkAlign (a.b.atByte off) (srcBase a.b)) := word_set (validReg _ (by decide)) _
  have f6 : Steady s u6 := f5.move (by simp [ScratchRegister,xreg])
  have m6 : bytes a u6 = bytes a s := (moveMem a u5 _ _ _ _).trans m5

  have run := r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  have baseSP (t : RAMMachine) (w : HasWord t 2 (a.b.fp .linuxRV)) : reg t .x2 = a.b.fp .linuxRV := by
    have q : t.regs.get? .x2 = some (a.b.fp .linuxRV) := w
    simp [reg,q]
  rw [atMove18,atMove22,atMove24,atMove26,atMove28,atMove32,baseSP _ sp1,baseSP _ sp3,cur,out] at run
  refine ⟨u6,?_,p6,(q.move (dst := 13) (by decide)).move (by decide),h6,f6,m6⟩
  rw [enterLog,e.located.entry]
  exact run

end Quic.PacketBuild.RISCV64
