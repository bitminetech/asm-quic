import Proofs.QuicOnEERISCV64RepeatALPN

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def offerLog (b : Buffers) : List Event :=
  [⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[(.read,slot .linuxRV b 8,8)]⟩,
   ⟨address b.entry 284,fetchWidth (address b.entry 284) 284,[]⟩]

theorem offerScope (e : Loaded l a) : Scoped .linuxRV a.b (offerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 282)
    (by change 282 + _ ≤ 388;have := (fw 282).2;omega) (fw 282).1 (singleAccess
      (x := (.read,slot .linuxRV a.b 8,8))
      (show reads .linuxRV a.b (slot .linuxRV a.b 8) 8 from .inr (.inr (.inl
        (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 8) (by omega) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by change 284 + _ ≤ 388;have := (fw 284).2;omega) (fw 284).1 noAccess) ?_
  exact .empty

theorem offer (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 282 cur xs q mark)
    (value : wordAt (bytes a s) (slot .linuxRV a.b 8) = (AlpnLibp2p.reference payload).2) :
    ∃ t, Route engine .linuxRV a.b c ((offerLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if AlpnLibp2p.offersLibp2p payload then 286 else 346) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  have fit := e.geometry.slotValid (i := 8) (n := 8) (by omega) (by decide)
  have data : mappedBytes (mapping a s) (cell .linuxRV a.b 120) 8 =
      (AlpnLibp2p.reference payload).2 := (mappedWord (a := a) (s := s) fit rfl).trans value
  obtain ⟨r0,p1⟩ := one_load8 e f.pc (src := 2) (dst := 10) (by decide +kernel)
    (inst282 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ f.sp 120 rfl
    (cell .linuxRV a.b 120) rfl
    ⟨by decide,(wordSlot e.geometry (d := 120) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (e.geometry.frameRead (d := 120) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u := regStep l.actualEntry 282 s 10 (AlpnLibp2p.reference payload).2
  change At (a := a) l u 284 at p1
  have g1 : ScanAt l a u 284 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (AlpnLibp2p.reference payload).2 := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 346)
    (by decide +kernel) (inst284 u (e.controls _ p1.frame).2.1) .eq 62 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 282) 282 s,observe (address l.actualEntry 284) 284 u] =
      offerLog a.b := by
    rw [← e.located.entry,offerLog,show slot .linuxRV a.b 8 = reg s .x2 + 120 by rw [reg2 f.sp];rfl]
    rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (offerScope e)
  have cursor : HasWord u 19 cur := h.cursor.regKeep (by decide)
  have flag : (AlpnLibp2p.reference payload).2 = 0 ↔ AlpnLibp2p.offersLibp2p payload = false := by
    unfold AlpnLibp2p.reference
    cases AlpnLibp2p.offersLibp2p payload <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases eq : AlpnLibp2p.offersLibp2p payload
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨⟨⟨br.2,g1.exit.sp.jump,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.jump,g1.limit.jump,g1.work.jump,g1.flags.jump,?_⟩,h.input,cursor.jump⟩⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.jump,hi.jump⟩
  · simp only [eq,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨⟨⟨br.2,g1.exit.sp.skip,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.skip,g1.limit.skip,g1.work.skip,g1.flags.skip,?_⟩,h.input,cursor.skip⟩⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.skip,hi.skip⟩

end Quic.OnEE.RISCV64
