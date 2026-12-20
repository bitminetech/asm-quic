import Proofs.QuicFramesOutRISCV64MoveUtil

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : VarField}


variable {x y n : Address}
structure Three (s : RAMMachine) (x y n : Address) : Prop where
  dst : HasWord s 10 x
  src : HasWord s 11 y
  left : HasWord s 12 n

theorem Three.skip {pos : Nat} {b : Address} (h : Three s x y n) :
    Three (skipStep b pos s) x y n :=
  ⟨h.dst.skip,h.src.skip,h.left.skip⟩

theorem Three.jump {pos : Nat} {b d : Address} (h : Three s x y n) :
    Three (jumpStep b pos s d) x y n :=
  ⟨h.dst.jump,h.src.jump,h.left.jump⟩

theorem Three.move {pos dst : Nat} {b d : Address} (h : Three s x y n)
    (ne : dst = 13 ∨ dst = 14 ∨ dst = 15) :
    Three (regStep b pos s dst d) x y n := by
  rcases ne with rfl|rfl|rfl <;>
    exact ⟨h.dst.regKeep (by decide),h.src.regKeep (by decide),h.left.regKeep (by decide)⟩

theorem Three.store {pos w : Nat} {b ptr : Address} {d : BitVec (8*w)} (h : Three s x y n) :
    Three (storeStep b pos s ptr w d) x y n :=
  ⟨h.dst.storeKeep,h.src.storeKeep,h.left.storeKeep⟩

theorem Three.see11 (h : Three s x y n) : reg s .x11 = y := by
  have eq : s.regs.get? .x11 = some y := h.src
  simp [reg,eq]

theorem Steady.chain (h : Steady s t) {u : RAMMachine} (d : Steady t u) :
    Steady s u := fun j hj => (d _ hj).trans (h _ hj)

theorem wordBack (x : Address) : x + sign_extend (m := 64) (-8 : BitVec 12) = x - 8 := by
  rw [BitVec.sub_eq_add_neg];rfl

theorem byteBack (x : Address) : x + sign_extend (m := 64) (-1 : BitVec 12) = x - 1 := by
  rw [BitVec.sub_eq_add_neg];rfl

def wordAdvanceLog (b : Buffers) (k : VarField) : List Event :=
  [⟨address b.entry (putBegin k + 46),fetchWidth (address b.entry (putBegin k + 46)) (putBegin k + 46),[]⟩, ⟨address b.entry (putBegin k + 48),fetchWidth (address b.entry (putBegin k + 48)) (putBegin k + 48),[]⟩, ⟨address b.entry (putBegin k + 50),fetchWidth (address b.entry (putBegin k + 50)) (putBegin k + 50),[]⟩, ⟨address b.entry (putBegin k + 52),fetchWidth (address b.entry (putBegin k + 52)) (putBegin k + 52),[]⟩]

theorem wordAdvance (e : Loaded l a) (p0 : At (a := a) l s (putBegin k + 46)) (q : Three s x y n) :
    ∃ t, Runs a (wordAdvanceLog a.b k) s t ∧ At (a := a) l t (putBegin k + 38) ∧
      Three t (x + 8) (y + 8) (n - 8) ∧ Steady s t ∧ (HasWord s 14 8 → HasWord t 14 8) ∧ bytes a t = bytes a s := by
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 10) (dst := 10) (moveSite46 k).1 (decodeMove46 e p0)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) x q.dst 8 (moveEnc46 k)
  let u1 := regStep l.actualEntry (putBegin k + 46) s 10 (x + 8)
  rw [(moveSite46 k).2] at p1
  change At (a := a) l u1 (putBegin k + 48) at p1
  have h0 : HasWord u1 10 (x + 8) := word_set (validReg _ (by decide)) _
  have st0 : Steady s u1 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have m0 : bytes a u1 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 11) (dst := 11) (moveSite48 k).1 (decodeMove48 e p1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) y (q.src.regKeep (by decide)) 8 (moveEnc48 k)
  let u2 := regStep l.actualEntry (putBegin k + 48) u1 11 (y + 8)
  rw [(moveSite48 k).2] at p2
  change At (a := a) l u2 (putBegin k + 50) at p2
  have h1 : HasWord u2 11 (y + 8) := word_set (validReg _ (by decide)) _
  have st1 : Steady s u2 := st0.move (by simp [ScratchRegister,xreg])
  have m1 : bytes a u2 = bytes a u1 := moveMem a u1 _ _ _ _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 12) (dst := 12) (moveSite50 k).1 (decodeMove50 e p2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) n ((q.left.regKeep (by decide)).regKeep (by decide)) (-8) (moveEnc50 k)
  rw [wordBack] at r2 p3
  let u3 := regStep l.actualEntry (putBegin k + 50) u2 12 (n - 8)
  rw [(moveSite50 k).2] at p3
  change At (a := a) l u3 (putBegin k + 52) at p3
  have h2 : HasWord u3 12 (n - 8) := word_set (validReg _ (by decide)) _
  have st2 : Steady s u3 := st1.move (by simp [ScratchRegister,xreg])
  have m2 : bytes a u3 = bytes a u2 := moveMem a u2 _ _ _ _
  obtain ⟨r3,p4⟩ := one_jal e p3 (moveSite52 k).1 (decodeMove52 e p3) (-14) (moveEnc52 k) (moveTo52 k _) (moveEven52 k)
  have run := r0.append (r1.append (r2.append r3))
  rw [atMove46,atMove48,atMove50,atMove52] at run
  refine ⟨_,?_,p4,Three.jump ⟨(h0.regKeep (by decide)).regKeep (by decide),
    h1.regKeep (by decide),h2⟩,st2.jump,fun z => (((z.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump,
    (jumpMem a u3 _ _ _).trans (m2.trans (m1.trans m0))⟩
  rw [wordAdvanceLog,e.located.entry]
  exact run

def byteAdvanceLog (b : Buffers) (k : VarField) : List Event :=
  [⟨address b.entry (putBegin k + 64),fetchWidth (address b.entry (putBegin k + 64)) (putBegin k + 64),[]⟩, ⟨address b.entry (putBegin k + 66),fetchWidth (address b.entry (putBegin k + 66)) (putBegin k + 66),[]⟩, ⟨address b.entry (putBegin k + 68),fetchWidth (address b.entry (putBegin k + 68)) (putBegin k + 68),[]⟩, ⟨address b.entry (putBegin k + 70),fetchWidth (address b.entry (putBegin k + 70)) (putBegin k + 70),[]⟩]

theorem byteAdvance (e : Loaded l a) (p0 : At (a := a) l s (putBegin k + 64)) (q : Three s x y n) :
    ∃ t, Runs a (byteAdvanceLog a.b k) s t ∧ At (a := a) l t (putBegin k + 54) ∧
      Three t (x + 1) (y + 1) (n - 1) ∧ Steady s t ∧ bytes a t = bytes a s := by
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 10) (dst := 10) (moveSite64 k).1 (decodeMove64 e p0)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) x q.dst 1 (moveEnc64 k)
  let u1 := regStep l.actualEntry (putBegin k + 64) s 10 (x + 1)
  rw [(moveSite64 k).2] at p1
  change At (a := a) l u1 (putBegin k + 66) at p1
  have h0 : HasWord u1 10 (x + 1) := word_set (validReg _ (by decide)) _
  have st0 : Steady s u1 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have m0 : bytes a u1 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 11) (dst := 11) (moveSite66 k).1 (decodeMove66 e p1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) y (q.src.regKeep (by decide)) 1 (moveEnc66 k)
  let u2 := regStep l.actualEntry (putBegin k + 66) u1 11 (y + 1)
  rw [(moveSite66 k).2] at p2
  change At (a := a) l u2 (putBegin k + 68) at p2
  have h1 : HasWord u2 11 (y + 1) := word_set (validReg _ (by decide)) _
  have st1 : Steady s u2 := st0.move (by simp [ScratchRegister,xreg])
  have m1 : bytes a u2 = bytes a u1 := moveMem a u1 _ _ _ _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 12) (dst := 12) (moveSite68 k).1 (decodeMove68 e p2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) n ((q.left.regKeep (by decide)).regKeep (by decide)) (-1) (moveEnc68 k)
  rw [byteBack] at r2 p3
  let u3 := regStep l.actualEntry (putBegin k + 68) u2 12 (n - 1)
  rw [(moveSite68 k).2] at p3
  change At (a := a) l u3 (putBegin k + 70) at p3
  have h2 : HasWord u3 12 (n - 1) := word_set (validReg _ (by decide)) _
  have st2 : Steady s u3 := st1.move (by simp [ScratchRegister,xreg])
  have m2 : bytes a u3 = bytes a u2 := moveMem a u2 _ _ _ _
  obtain ⟨r3,p4⟩ := one_jal e p3 (moveSite70 k).1 (decodeMove70 e p3) (-16) (moveEnc70 k) (moveTo70 k _) (moveEven70 k)
  have run := r0.append (r1.append (r2.append r3))
  rw [atMove64,atMove66,atMove68,atMove70] at run
  refine ⟨_,?_,p4,Three.jump ⟨(h0.regKeep (by decide)).regKeep (by decide),
    h1.regKeep (by decide),h2⟩,st2.jump,(jumpMem a u3 _ _ _).trans (m2.trans (m1.trans m0))⟩
  rw [byteAdvanceLog,e.located.entry]
  exact run

end Quic.FramesOut.RISCV64
