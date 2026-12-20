import Proofs.QuicOnClientHelloAddressing
import Proofs.QuicOnClientHelloRISCV64SuiteSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)

def fitLog (b : Buffers) : List Event :=
  [⟨address b.entry 214,fetchWidth (address b.entry 214) 214,[]⟩,
   ⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[]⟩]

theorem fitScope (e : Loaded l a) : Scoped .linuxRV a.b (fitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 214)
    (by change 214 + _ ≤ 1482;have := (fw 214).2;omega) (fw 214).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 218)
    (by change 218 + _ ≤ 1482;have := (fw 218).2;omega) (fw 218).1 noAccess) ?_
  exact .empty

theorem fitSuites (e : Loaded l a) (room : a.b.lengthRoom) (c : Children RAMMachine)
    {xs : Wire} {n : Nat} (h : SuiteLengthAt l a s xs 214)
    (value : HasWord s 11 (BitVec.ofNat 64 n)) (bound : n < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((fitLog a.b).map Observation.step) s t ∧
      SuiteLengthAt l a t xs (if xs.length < n then 1412 else 222) ∧
      HasWord t 19 (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := by
  have f := h.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 10) (rhs := 11) (dst := 19) (by decide +kernel)
    (inst214 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.next value rfl
  let u := regStep l.actualEntry 214 s 19 (a.b.start+2+32+1+2 + BitVec.ofNat 64 n)
  change At (a := a) l u 218 at p1
  have w19 : HasWord u 19 (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have w2 : HasWord u 2 (a.b.fp .linuxRV) :=
    h.exit.sp.regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection :=
    h.conn.regKeep (by decide)
  have w10 : HasWord u 10 (a.b.start+2+32+1+2) :=
    h.next.regKeep (by decide)
  have w26 : HasWord u 26 a.b.work :=
    h.work.regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop :=
    h.limit.regKeep (by decide)
  have w18 : HasWord u 18 a.b.tls :=
    h.tls.regKeep (by decide)
  have w25 : HasWord u 25 a.b.stateBase :=
    h.base.regKeep (by decide)
  have w22 : HasWord u 22 0 :=
    h.key.regKeep (by decide)
  have w24 : HasWord u 24 0 :=
    h.group.regKeep (by decide)
  have w21 : HasWord u 21 0 :=
    h.flags.regKeep (by decide)
  have cmp := one_bltu e p1 (lhs := 20) (rhs := 19) (target := 1412)
    (by decide +kernel) (inst218 u (e.controls _ p1.frame).2.2) 1194 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w20 w19 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 214) 214 s,observe (address l.actualEntry 218) 218 u] =
      fitLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (fitScope e)
  simp only [decide_eq_true_eq,h.tail.pastEnd room bound] at cmp run
  by_cases short : xs.length < n
  · simp only [if_pos short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.tail,
      w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump⟩,w19.jump⟩
  · simp only [if_neg short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.tail,
      w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip⟩,w19.skip⟩

end Quic.OnClientHello.RISCV64
