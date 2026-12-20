import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Positive

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def moveLossLog (b : Buffers) : List Event :=
  [⟨address b.entry 690,fetchWidth (address b.entry 690) 690,[(.read,b.stream+136,8)]⟩,
   ⟨address b.entry 694,fetchWidth (address b.entry 694) 694,[(.read,b.stream+144,8)]⟩,
   ⟨address b.entry 698,fetchWidth (address b.entry 698) 698,[]⟩,
   ⟨address b.entry 700,fetchWidth (address b.entry 700) 700,[(.write,b.stream+136,8)]⟩]

theorem moveLossScope (e : Loaded l a) : Scoped .linuxRV a.b (moveLossLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 690)
    (by change 690 + _ ≤ 1040;have := (fw 690).2;omega) (fw 690).1 (singleAccess
      (x := (.read,a.b.stream+136,8)) (show reads .linuxRV a.b (a.b.stream+136) 8 from
        .inl (g.streamRead (i := 136) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 694)
    (by change 694 + _ ≤ 1040;have := (fw 694).2;omega) (fw 694).1 (singleAccess
      (x := (.read,a.b.stream+144,8)) (show reads .linuxRV a.b (a.b.stream+144) 8 from
        .inl (g.streamRead (i := 144) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 698)
    (by change 698 + _ ≤ 1040;have := (fw 698).2;omega) (fw 698).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 700)
    (by change 700 + _ ≤ 1040;have := (fw 700).2;omega) (fw 700).1 (singleAccess
      (x := (.write,a.b.stream+136,8)) (headWrite .linuxRV a.b))) ?_
  exact .empty

theorem moveLoss (e : Loaded l a) (src : DataAt l a s 690 q)
    (actual : HasNat s 10 n) (fit : (q.losses.slot 0).first+n < 2^64) :
    ∃ t, Path engine .linuxRV a.b (moveLossLog a.b) s t ∧
      DataAt l a t 704 (moveHead q n) ∧
      HasNat t 6 ((q.losses.slot 0).first+n) ∧ HasNat t 7 (q.losses.slot 0).stop := by
  have g := e.geometry
  have wr := headWrite .linuxRV a.b
  obtain ⟨first,last⟩ := LossImage.head (q := q) (src.words e).losses
  obtain ⟨h,m,bank,data⟩ := src
  obtain ⟨countWord,hc,actual⟩ := actual
  have sum := wordAdd first actual fit
  have p0 := h.atSite
  let x := mappedBytes (mapping a s) (a.b.stream+136) 8
  let y := mappedBytes (mapping a s) (a.b.stream+144) 8
  have h0 := h
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 6) (by decide +kernel)
    (inst690 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h0.stream 136 rfl (a.b.stream+136) rfl
    ⟨by decide,e.geometry.streamAligned (i := 136) (by decide) (by decide),
      .inl (e.geometry.streamRead (i := 136) (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u1 := regStep l.actualEntry 690 s 6 x
  change At (a := a) l u1 694 at p1
  have h1 := h0.regNext p1 (by decide)
  have ev0 := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 690,fetchWidth (address l.actualEntry 690) 690,
    [(.read,reg s .x18+136,8)]⟩] s u1 at ev0
  have loc0 : reg s .x18 = a.b.stream := by
    have get : s.regs.get? .x18 = some a.b.stream := h0.stream
    simp [reg,get]
  rw [loc0] at ev0
  have arg1 : HasWord u1 6 x := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 18) (dst := 7) (by decide +kernel)
    (inst694 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1.stream 144 rfl (a.b.stream+144) rfl
    ⟨by decide,e.geometry.streamAligned (i := 144) (by decide) (by decide),
      .inl (e.geometry.streamRead (i := 144) (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u2 := regStep l.actualEntry 694 u1 7 y
  change At (a := a) l u2 698 at p2
  have h2 := h1.regNext p2 (by decide)
  have ev1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 694,fetchWidth (address l.actualEntry 694) 694,
    [(.read,reg u1 .x18+144,8)]⟩] u1 u2 at ev1
  have loc1 : reg u1 .x18 = a.b.stream := by
    have get : u1.regs.get? .x18 = some a.b.stream := h1.stream
    simp [reg,get]
  rw [loc1] at ev1
  have arg2 : HasWord u2 6 x := arg1.regKeep (by decide)
  have grant : canWrite a.b (a.b.stream+136) 8 :=
    ⟨by decide,g.streamAligned (i := 136) (by decide) (by decide),wr⟩
  let total := x+countWord
  have argEnd : HasWord u2 7 y := word_set (validReg _ (by decide)) _
  have count : HasWord u2 10 countWord := (hc.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_add e p2 (lhs := 6) (rhs := 10) (dst := 6) (by decide +kernel)
    (inst698 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) x _ arg2 count rfl
  let u3 := regStep l.actualEntry 698 u2 6 total
  change At (a := a) l u3 700 at p3
  have h3 := h2.regNext p3 (by decide)
  have arg3 : HasWord u3 6 total := word_set (validReg _ (by decide)) _
  have payload : HasWord u3 6 total := arg3
  obtain ⟨r3,p4⟩ := one_store8 e p3 (base := 18) (src := 6) (by decide +kernel)
    (inst700 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.stream+136) h3.stream payload 136 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 700 u3 (a.physical (a.b.stream+136)) 8 (total.setWidth (8*8))
  change At (a := a) l t 704 at p4
  have same : bytes a t = Quic.StreamFree.Registered.written (bytes a s) (a.b.stream+136) total :=
    store_bytes e (s := stage l.actualEntry 700 u3) (g.writeValid wr) grant total
  have ev3 := r3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 700,fetchWidth (address l.actualEntry 700) 700,
    [(.write,reg u3 .x18+136,8)]⟩] u3 t at ev3
  have loc3 : reg u3 .x18+136 = a.b.stream+136 := by
    have get : u3.regs.get? .x18 = some (a.b.stream) := h3.stream
    simp [reg,get]
  rw [loc3] at ev3
  rw [moveLossLog,e.located.entry]
  exact ⟨t,ev0.append (ev1.append (r2.path.append ev3)),⟨h3.storeNext p4,
    _,bank.writeState g (g.streamRead (i := 136) (by decide)) same,data.move g sum⟩,
    ⟨total,payload.storeKeep,sum⟩,⟨y,(argEnd.regKeep (by decide)).storeKeep,last⟩⟩

end Quic.StreamOut.RISCV64
