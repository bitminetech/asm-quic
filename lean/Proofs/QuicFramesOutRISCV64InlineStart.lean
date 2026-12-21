import Proofs.QuicFramesOutRISCV64InlineWalk
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}

def inlineStartLog (b : Buffers) : List Event :=
  [⟨address b.entry 704,fetchWidth (address b.entry 704) 704,[(.read,cell .linuxRV b 224,8)]⟩,
   ⟨address b.entry 706,fetchWidth (address b.entry 706) 706,[]⟩,
   ⟨address b.entry 710,fetchWidth (address b.entry 710) 710,[]⟩,
   ⟨address b.entry 712,fetchWidth (address b.entry 712) 712,[]⟩]

theorem inlineStartScope (e : Loaded l a) : Scoped .linuxRV a.b (inlineStartLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 704)
    (by change 704 + _ ≤ 1012;have := (fw 704).2;omega) (fw 704).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 224,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 224) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 706)
    (by change 706 + _ ≤ 1012;have := (fw 706).2;omega) (fw 706).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 710)
    (by change 710 + _ ≤ 1012;have := (fw 710).2;omega) (fw 710).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 712)
    (by change 712 + _ ≤ 1012;have := (fw 712).2;omega) (fw 712).1 noAccess) ?_
  exact .empty

theorem startInline (e : Loaded l a) (before : Pointers l a s 704 q)
    (go : emitCrypto a.b q = true) (bad : ¬copyAligned a.b q (payloadStart a.b q)) :
    ∃ t, Path engine .linuxRV a.b (inlineStartLog a.b) s t ∧
      Inline l a q (bytes a s) t 732 0 (sendCount a.b q) := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have room := payloadRoomOf go
  have filled := Progress.start room (room.view g e.ownership bank view)
  have hit : (224,sendWord a.b q) ∈ copySlots a q := .tail _ (.head _)
  have p := h.atSite
  have ok : canRead a.b (cell .linuxRV a.b 224) 8 :=
    ⟨by decide,g.cellAlign (d := 224) (by decide) (by decide),bank.cellRead g hit⟩
  obtain ⟨mv,p1⟩ := one_load8 e p (src := 2) (dst := 12) (by decide +kernel)
    (inst704 s (e.controls _ p.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 224 rfl (cell .linuxRV a.b 224) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have word : mappedBytes (mapping a s) (cell .linuxRV a.b 224) 8 = sendWord a.b q :=
    (mappedWord (bank.cellValid g hit) rfl).trans (bank.value _ _ hit)
  rw [word] at mv p1
  let u := regStep l.actualEntry 704 s 12 (sendWord a.b q)
  change At (a := a) l u 706 at p1
  have h1 : Active l a u 706 (sizeCursor a.b q) := h.regNext p1 (by decide)
  have count : HasWord u 12 (sendWord a.b q) := word_set (validReg _ (by decide)) _
  have d : HasWord u 10 (a.b.atByte (payloadStart a.b q)) := before.dst.regKeep (by decide)
  have src0 : HasWord u 11 (sourceAt a.b q) := before.src.regKeep (by decide)
  have step := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 704,fetchWidth (address l.actualEntry 704) 704,
    [(.read,reg s .x2+224,8)]⟩] s u at step
  rw [reg2 h.sp] at step
  obtain ⟨r0,p2⟩ := one_or e p1 (by decide +kernel) (inst706 u (e.controls _ p1.frame).2.2)
    (lhs := 10) (rhs := 11) (dst := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ d src0 rfl
  let dst := a.b.atByte (payloadStart a.b q)
  let src := sourceAt a.b q
  let v := regStep l.actualEntry 706 u 13 (dst ||| src)
  change At (a := a) l v 710 at p2
  have h2 : Active l a v 710 (sizeCursor a.b q) := h1.regNext p2 (by decide)
  have mix : HasWord v 13 (dst ||| src) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p3⟩ := one_andi e p2 (by decide +kernel) (inst710 v (e.controls _ p2.frame).2.1)
    (src := 13) (dst := 13) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ mix 7 rfl
  let w := regStep l.actualEntry 710 v 13 (checkAlign dst src)
  change At (a := a) l w 712 at p3
  have h3 : Active l a w 712 (sizeCursor a.b q) := h2.regNext p3 (by decide)
  have mask : HasWord w 13 (checkAlign dst src) := word_set (validReg _ (by decide)) _
  have d1 : HasWord v 10 dst := d.regKeep (by decide)
  have s1 : HasWord v 11 src := src0.regKeep (by decide)
  have d2 : HasWord w 10 dst := d1.regKeep (by decide)
  have s2 : HasWord w 11 src := s1.regKeep (by decide)
  have run := one_branch e p3 (lhs := 13) (rhs := 0) (target := 732) (by decide +kernel)
    (inst712 w (e.controls _ p3.frame).2.1) .ne 20 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) mask rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have nz : checkAlign dst src ≠ 0 := fun eq => bad ((copyMask _ _ _).mp eq)
  simp only [Condition.holds,decide_eq_true_eq,if_pos nz] at run
  have c2 : HasWord v 12 (sendWord a.b q) := count.regKeep (by decide)
  have c3 : HasWord w 12 (sendWord a.b q) := c2.regKeep (by decide)
  have same : bytes a (jumpStep l.actualEntry 712 w (address l.actualEntry 732)) = bytes a s :=
    (jumpMem a w _ _ _).trans ((moveMem a v _ _ _ _).trans
      ((moveMem a u _ _ _ _).trans (moveMem a s _ _ _ _)))
  rw [inlineStartLog,e.located.entry]
  refine ⟨_,step.append (r0.path.append (r1.path.append run.1.path)),h3.jumpNext run.2,?_,
    Nat.zero_add _,?_,?_,c3.jump⟩
  · rw [same];exact filled
  · rw [show ∀ x : Address, address x 0 = x from fun x => BitVec.add_zero x];exact d2.jump
  · rw [show ∀ x : Address, address x 0 = x from fun x => BitVec.add_zero x];exact s2.jump

end Quic.FramesOut.RISCV64
