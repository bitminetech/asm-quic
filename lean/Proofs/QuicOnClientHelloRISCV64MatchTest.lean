import Proofs.QuicOnClientHelloRISCV64MatchTestSites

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def signatureTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 1214,fetchWidth (address b.entry 1214) 1214,[(.read,slot .linuxRV b 8,8)]⟩,
   ⟨address b.entry 1216,fetchWidth (address b.entry 1216) 1216,[]⟩]

theorem signatureTestScope (e : Loaded l a) : Scoped .linuxRV a.b (signatureTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1214)
    (by change 1214 + _ ≤ 1482;have := (fw 1214).2;omega) (fw 1214).1 (singleAccess
      (x := (.read,slot .linuxRV a.b 8,8))
      (show reads .linuxRV a.b (slot .linuxRV a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1216)
    (by change 1216 + _ ≤ 1482;have := (fw 1216).2;omega) (fw 1216).1 noAccess) ?_
  exact .empty

theorem signatureTest (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 1214 cur xs q mark)
    (value : wordAt (bytes a s) (slot .linuxRV a.b 8) = (SigalgsOk.reference payload).2) :
    ∃ t, Route engine .linuxRV a.b c ((signatureTestLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if SigalgsOk.offersP256 payload then 1220 else 458) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have data : mappedBytes (mapping a s) (cell .linuxRV a.b 120) 8 =
      (SigalgsOk.reference payload).2 := (mappedWord (a := a) (s := s) fit rfl).trans value
  obtain ⟨r0,p1⟩ := one_load8 e f.pc (src := 2) (dst := 10) (by decide +kernel)
    (inst1214 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ f.sp 120 rfl
    (cell .linuxRV a.b 120) rfl
    ⟨by decide,(wordSlot e.geometry (d := 120) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (e.geometry.frameRead (d := 120) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u := regStep l.actualEntry 1214 s 10 (SigalgsOk.reference payload).2
  change At (a := a) l u 1216 at p1
  have g1 : ScanAt l a u 1216 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (SigalgsOk.reference payload).2 := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 458)
    (by decide +kernel) (inst1216 u (e.controls _ p1.frame).2.2) .eq (-758) _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1214) 1214 s,observe (address l.actualEntry 1216) 1216 u] =
      signatureTestLog a.b := by
    rw [← e.located.entry,signatureTestLog,show slot .linuxRV a.b 8 = reg s .x2 + 120 by rw [reg2 f.sp];rfl]
    rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (signatureTestScope e)
  have cursor : HasWord u 19 cur := h.cursor.regKeep (by decide)
  have flag : (SigalgsOk.reference payload).2 = 0 ↔ SigalgsOk.offersP256 payload = false := by
    unfold SigalgsOk.reference
    cases SigalgsOk.offersP256 payload <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases eq : SigalgsOk.offersP256 payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,g1.jump br.2,h.input,cursor.jump⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,g1.skip br.2,h.input,cursor.skip⟩

def alpnTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 1280,fetchWidth (address b.entry 1280) 1280,[(.read,slot .linuxRV b 8,8)]⟩,
   ⟨address b.entry 1282,fetchWidth (address b.entry 1282) 1282,[]⟩]

theorem alpnTestScope (e : Loaded l a) : Scoped .linuxRV a.b (alpnTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1280)
    (by change 1280 + _ ≤ 1482;have := (fw 1280).2;omega) (fw 1280).1 (singleAccess
      (x := (.read,slot .linuxRV a.b 8,8))
      (show reads .linuxRV a.b (slot .linuxRV a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1282)
    (by change 1282 + _ ≤ 1482;have := (fw 1282).2;omega) (fw 1282).1 noAccess) ?_
  exact .empty

theorem alpnTest (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 1280 cur xs q mark)
    (value : wordAt (bytes a s) (slot .linuxRV a.b 8) = (AlpnLibp2p.reference payload).2) :
    ∃ t, Route engine .linuxRV a.b c ((alpnTestLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if AlpnLibp2p.offersLibp2p payload then 1286 else 458) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have data : mappedBytes (mapping a s) (cell .linuxRV a.b 120) 8 =
      (AlpnLibp2p.reference payload).2 := (mappedWord (a := a) (s := s) fit rfl).trans value
  obtain ⟨r0,p1⟩ := one_load8 e f.pc (src := 2) (dst := 10) (by decide +kernel)
    (inst1280 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ f.sp 120 rfl
    (cell .linuxRV a.b 120) rfl
    ⟨by decide,(wordSlot e.geometry (d := 120) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (e.geometry.frameRead (d := 120) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u := regStep l.actualEntry 1280 s 10 (AlpnLibp2p.reference payload).2
  change At (a := a) l u 1282 at p1
  have g1 : ScanAt l a u 1282 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (AlpnLibp2p.reference payload).2 := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 458)
    (by decide +kernel) (inst1282 u (e.controls _ p1.frame).2.2) .eq (-824) _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1280) 1280 s,observe (address l.actualEntry 1282) 1282 u] =
      alpnTestLog a.b := by
    rw [← e.located.entry,alpnTestLog,show slot .linuxRV a.b 8 = reg s .x2 + 120 by rw [reg2 f.sp];rfl]
    rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (alpnTestScope e)
  have cursor : HasWord u 19 cur := h.cursor.regKeep (by decide)
  have flag : (AlpnLibp2p.reference payload).2 = 0 ↔ AlpnLibp2p.offersLibp2p payload = false := by
    unfold AlpnLibp2p.reference
    cases AlpnLibp2p.offersLibp2p payload <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases eq : AlpnLibp2p.offersLibp2p payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,g1.jump br.2,h.input,cursor.jump⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,g1.skip br.2,h.input,cursor.skip⟩

end Quic.OnClientHello.RISCV64
