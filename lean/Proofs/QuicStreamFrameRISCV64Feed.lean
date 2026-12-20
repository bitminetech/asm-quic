import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64FeedSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

def feedPC : Field → Nat
  | .streamID => 254
  | .streamOffset => 274

def feedLog (b : Buffers) (j : Field) : List Event :=
  [⟨address b.entry (feedPC j),fetchWidth (address b.entry (feedPC j)) (feedPC j),[]⟩,
   ⟨address b.entry (feedPC j+2),fetchWidth (address b.entry (feedPC j+2)) (feedPC j+2),[(.read,j.out .linuxRV b,8)]⟩]

theorem feedScope (e : Loaded l a) (j : Field) :
    Scoped .linuxRV a.b (feedLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold feedLog
  refine Scoped.cons (g.observed (d := feedPC j)
    (by change _ ≤ 424;have := (fw (feedPC j)).2; cases j <;> simp only [feedPC] at * <;> omega) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := feedPC j+2)
    (by change _ ≤ 424;have := (fw (feedPC j+2)).2; cases j <;> simp only [feedPC] at * <;> omega) (fw _).1 (singleAccess
      (x := (.read,j.out .linuxRV a.b,8)) (show reads .linuxRV a.b (j.out .linuxRV a.b) 8 from
        .inr (.inr (.inr (.inr (subinside (j.outStack g) (includes (by change 8 ≤ 16;decide))))))))) ?_
  exact .empty

variable {fit : representable a.b.q} {j : Field}

theorem beginField (e : Loaded l a) (w : Writing l a fit s (feedPC j) (beforeField a.b.q fit j)) :
    ∃ t, Path engine .linuxRV a.b (feedLog a.b j) s t ∧
      Moving l a fit j t 0 (j.encoded a.b.q fit).length := by
  have h := w.exitAt
  have g := e.geometry
  have data := w.filled.field g j
  have room : inside (a.b.stack .linuxRV) (j.out .linuxRV a.b) 8 :=
    subinside (j.outStack g) (includes (by change 8 ≤ 16;decide))
  have len : mappedBytes (mapping a s) (j.out .linuxRV a.b) 8 =
      BitVec.ofNat 64 (j.encoded a.b.q fit).length :=
    (mappedWord (j.widthValid g) rfl).trans data.size
  have entry : progressPC j (j.encoded a.b.q fit).length = loopPC j := by
    rw [progressPC,if_neg (Nat.ne_of_gt (j.positive _ fit))]
  have permit : canRead a.b (j.out .linuxRV a.b) 8 :=
    ⟨by decide,j.outAlign g,.inr (.inr (.inr (.inr room)))⟩
  cases j
  · obtain ⟨r0,p1⟩ := one_addi e h.pc (src := 2) (dst := 11) (by decide +kernel)
      (inst254 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.sp 128 rfl
    let u := regStep l.actualEntry 254 s 11 (a.b.fp .linuxRV+128)
    change At (a := a) l u 256 s at p1
    have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
    have source : HasWord u 11 (fieldSource .linuxRV a.b .streamID 0) := by
      have eq : fieldSource .linuxRV a.b .streamID 0 = a.b.fp .linuxRV+128 := by
        unfold fieldSource Vput.wireAddress Field.out localPtr
        rw [BitVec.add_assoc];rfl
      rw [eq];exact word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 2) (dst := 12) (by decide +kernel)
      (inst256 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp 120 rfl (Field.streamID.out .linuxRV a.b) rfl permit
      (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
    have sz : mappedBytes (mapping a u) (Field.streamID.out .linuxRV a.b) 8 =
        BitVec.ofNat 64 (Field.streamID.encoded a.b.q fit).length := len
    rw [sz] at r1 p2
    let t := regStep l.actualEntry 256 u 12 (BitVec.ofNat 64 (Field.streamID.encoded a.b.q fit).length)
    change At (a := a) l t 258 s at p2
    have path := r1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 256,fetchWidth (address l.actualEntry 256) 256,
      [(.read,reg u .x2+120,8)]⟩] u t at path
    rw [reg2 sp] at path
    have keep {i : Nat} {v : Address} (prev : HasWord s i v) (n1 : xreg i ≠ xreg 11)
        (n2 : xreg i ≠ xreg 12) : HasWord t i v := by
      have mid : HasWord u i v := prev.regKeep n1
      exact mid.regKeep n2
    rw [feedLog,e.located.entry]
    refine ⟨t,r0.path.append path,?_,Nat.zero_add _,source.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
    rw [entry,partialStart]
    exact ⟨⟨p2.reset,sp.regKeep (by decide),h.bank⟩,w.filled,keep w.dest (by decide) (by decide),
      keep w.stream (by decide) (by decide),
      keep w.request (by decide) (by decide),
      keep w.packet (by decide) (by decide),
      keep w.report (by decide) (by decide),
      keep w.count (by decide) (by decide),
      keep w.total (by decide) (by decide),
    keep w.selectedFin (by decide) (by decide)⟩
  · obtain ⟨r0,p1⟩ := one_addi e h.pc (src := 2) (dst := 11) (by decide +kernel)
      (inst274 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.sp 144 rfl
    let u := regStep l.actualEntry 274 s 11 (a.b.fp .linuxRV+144)
    change At (a := a) l u 276 s at p1
    have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
    have source : HasWord u 11 (fieldSource .linuxRV a.b .streamOffset 0) := by
      have eq : fieldSource .linuxRV a.b .streamOffset 0 = a.b.fp .linuxRV+144 := by
        unfold fieldSource Vput.wireAddress Field.out localPtr
        rw [BitVec.add_assoc];rfl
      rw [eq];exact word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 2) (dst := 12) (by decide +kernel)
      (inst276 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ sp 136 rfl (Field.streamOffset.out .linuxRV a.b) rfl permit
      (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
    have sz : mappedBytes (mapping a u) (Field.streamOffset.out .linuxRV a.b) 8 =
        BitVec.ofNat 64 (Field.streamOffset.encoded a.b.q fit).length := len
    rw [sz] at r1 p2
    let t := regStep l.actualEntry 276 u 12 (BitVec.ofNat 64 (Field.streamOffset.encoded a.b.q fit).length)
    change At (a := a) l t 278 s at p2
    have path := r1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 276,fetchWidth (address l.actualEntry 276) 276,
      [(.read,reg u .x2+136,8)]⟩] u t at path
    rw [reg2 sp] at path
    have keep {i : Nat} {v : Address} (prev : HasWord s i v) (n1 : xreg i ≠ xreg 11)
        (n2 : xreg i ≠ xreg 12) : HasWord t i v := by
      have mid : HasWord u i v := prev.regKeep n1
      exact mid.regKeep n2
    rw [feedLog,e.located.entry]
    refine ⟨t,r0.path.append path,?_,Nat.zero_add _,source.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
    rw [entry,partialStart]
    exact ⟨⟨p2.reset,sp.regKeep (by decide),h.bank⟩,w.filled,keep w.dest (by decide) (by decide),
      keep w.stream (by decide) (by decide),
      keep w.request (by decide) (by decide),
      keep w.packet (by decide) (by decide),
      keep w.report (by decide) (by decide),
      keep w.count (by decide) (by decide),
      keep w.total (by decide) (by decide),
    keep w.selectedFin (by decide) (by decide)⟩

end Quic.StreamFrame.RISCV64
