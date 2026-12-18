import Proofs.QuicDerTimeRISCV64Size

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

variable {n i : Nat}

structure Issued (a : Invocation) (s : RAMMachine) (n i : Nat) : Prop where
  cursor : Cursor a s n i
  frame : Framed a s
  bank : Bank a (bytes a s)
  parsed : Parsed .linuxRV a.b a.input n i (bytes a s)
  staged : Staged a s i (piece a.input n i)
  stack : HasWord s 2 (frameBase a.b)

def issueLog (b : Buffers) : List Event :=
  [⟨b.entry + 144, 4, []⟩,
   ⟨b.entry + 146, 2, []⟩,
   ⟨b.entry + 148, 4, []⟩,
   ⟨b.entry + 150, 4, []⟩]

theorem issue (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (c : Sized a s n i) : ∃ t, Runs a (issueLog a.b) s t ∧ Issued a t n i := by
  have it := c.it
  have g := e.geometry
  have bound := sh.fits hi
  have small : (BitVec.ofNat 64 (piece a.input n i).length).toNat = (piece a.input n i).length := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

  have p : At (a := a) load s 144 := ⟨by rw [←e.link.current];exact it.pc,it.frame.1⟩
  obtain ⟨r0,p1⟩ := one_addi e p (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ it.stack 120 rfl
  have one : frameBase a.b + sign_extend (m := 64) (120 : BitVec 12) = a.b.stage .linuxRV + 8 := by
    rw [stageBase,BitVec.add_assoc]; rfl
  rw [one] at r0 p1
  let u1 := regStep load.actualEntry 144 s 10 (a.b.stage .linuxRV + 8)
  change At (a := a) load u1 146 at p1
  have sp : HasWord u1 2 (frameBase a.b) := it.stack.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp 112 rfl
  let u2 := regStep load.actualEntry 146 u1 11 (a.b.stage .linuxRV)
  change At (a := a) load u2 148 at p2
  have ptr : HasWord u2 19 (a.b.field .linuxRV i) :=
    (it.cursor.ptr.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_add e p2 (by decide) (lhs := 0) (rhs := 19) (dst := 12)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl ptr rfl
  rw [BitVec.zero_add] at r2 p3
  let u3 := regStep load.actualEntry 148 u2 12 (a.b.field .linuxRV i)
  change At (a := a) load u3 150 at p3
  have target : (buffers a).entry + BitVec.ofNat 64 150 +
      sign_extend (m := 64) (-198 : BitVec 21) = a.b.digitsEntry := by
    rw [BitVec.add_assoc]
    have link : (buffers a).entry = a.b.digitsEntry + 48 := e.link.target.symm
    rw [link,BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨r3,pc,frame,link⟩ := one_call e p3 (by decide) rfl (-198) rfl _ target
    (e.aligned (a.b.parser .linuxRV) (by simp [Buffers.images]))
  let v := callStep load.actualEntry 150 a.b.digitsEntry u3
  have after : Framed a v := it.frame.mem frame rfl
  have keep {k : Nat} {w : Address} (h : HasWord s k w)
      (d0 : xreg k ≠ .x10) (d1 : xreg k ≠ .x11) (d2 : xreg k ≠ .x12) (d3 : xreg k ≠ .x1) :
      HasWord v k w :=
    (((h.regKeep (dst := 10) d0).regKeep (dst := 11) d1).regKeep (dst := 12) d2).callKeep d3
  have sp' := keep it.stack (by decide) (by decide) (by decide) (by decide)
  have first : HasWord u1 10 (a.b.stage .linuxRV + 8) := word_set (validReg _ (by decide)) _
  have second : HasWord u2 11 (a.b.stage .linuxRV) := word_set (validReg _ (by decide)) _
  have third : HasWord u3 12 (a.b.field .linuxRV i) := word_set (validReg _ (by decide)) _
  have span : HasWord v 10 (a.b.stage .linuxRV + 8) :=
    ((first.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have cnt : HasWord v 11 (a.b.stage .linuxRV) := (second.regKeep (by decide)).callKeep (by decide)
  have dest : HasWord v 12 (a.b.field .linuxRV i) := third.callKeep (by decide)
  refine ⟨v,?_,?_,after,it.bank,it.parsed,
    ⟨pc,?_,link,frame.platform,span,cnt,dest,?_,?_⟩,sp'⟩
  · have path := r0.append (r1.append (r2.append r3))
    simp only [observe,e.width,List.cons_append,List.nil_append] at path
    unfold issueLog
    rw [e.link.current]
    exact path
  · constructor
    · exact keep it.cursor.pos (by decide) (by decide) (by decide) (by decide)
    · exact keep it.cursor.width (by decide) (by decide) (by decide) (by decide)
    · exact keep it.cursor.ptr (by decide) (by decide) (by decide) (by decide)
    · exact keep it.cursor.stop (by decide) (by decide) (by decide) (by decide)
    · exact keep it.cursor.tag (by decide) (by decide) (by decide) (by decide)
    · exact keep it.cursor.out (by decide) (by decide) (by decide) (by decide)
  · have eq : a.b.childSP .linuxRV = frameBase a.b := by
      simp [Buffers.childSP,Quic.Put24.Contract.Profile.stack,frame_eq]
    rw [eq];exact sp'
  · change (mappedBytes (mapping a s) (a.b.stage .linuxRV) 8).toNat = _
    rw [mappedWord g.countCell.fit (m := bytes a s) rfl,c.extent,small]
  · apply c.copied.slice g bound (mappedRead a.physical s)
    intro addr
    simp [bytes,mappedBytesView,mappedRead,addr.isLt]

end Quic.DerTime.RISCV64
