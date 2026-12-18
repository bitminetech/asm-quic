import Proofs.QuicSegmentAddRISCV64Pack


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def stageLog (b : Buffers) : List Event :=
  [⟨b.entry + 118,4,[]⟩,
   ⟨b.entry + 122,2,[]⟩,
   ⟨b.entry + 124,4,[(.write,frameBase b + 112,8)]⟩]

theorem stageScope (e : Loaded load a) :
    Scoped .linuxRV a.b (stageLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 118) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 122) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b + 112,8) from .inr (.inr (frameStore e 112 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem stageGap (e : Loaded load a) {m : Bytes} {g : Gap} {ns : List Nat}
    (c : Cursor a.x m g.start g.link ns) (pend : Pending a.x ns g)
    (d : Chosen a s m g) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Packed a t m g := by
  have it := d.link.iter
  have h := it.active
  have p41 : At (a := a) load s 118 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs41 : HasWord s 24 (BitVec.ofNat 64 g.stop) := d.stop
  have rhs41 : HasWord s 19 (BitVec.ofNat 64 g.start) := it.position
  obtain ⟨r41,p42⟩ := one_sub e p41 (by decide) (lhs := 24) (rhs := 19) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs41 rhs41 rfl
  let u42 := regStep load.actualEntry 118 s 10 (BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start)
  change At (a := a) load u42 122 at p42
  have lhs42 : HasWord u42 10 ((BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start)) := word_set (n := 10) (validReg _ (by decide)) _
  obtain ⟨r42,p43⟩ := one_addi e p42 (by decide) (src := 10) (dst := 10) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs42 24 rfl
  let u43 := regStep load.actualEntry 122 u42 10 ((BitVec.ofNat 64 g.stop - BitVec.ofNat 64 g.start) + 24)
  change At (a := a) load u43 124 at p43
  have sp : HasWord u43 2 (frameBase a.b) := ((h.stack).regKeep (by decide)).regKeep (by decide)
  have rq : HasWord u43 10 (BitVec.ofNat 64 g.requested) := by
    rw [←requestWord pend.nonempty]
    exact word_set (validReg _ (by decide)) _
  have wr : canWrite a.b (a.b.request .linuxRV) 8 :=
    ⟨by decide,e.geometry.request.2.2,.inr (.inr e.geometry.request.1)⟩
  obtain ⟨r43,p44⟩ := one_store8 e p43 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp rq 112 rfl rfl wr e.geometry.request.2.2
  let v := storeStep load.actualEntry 124 u43 (a.physical (a.b.request .linuxRV)) 8
    ((BitVec.ofNat 64 g.requested).setWidth 64)
  change At (a := a) load v 126 at p44
  obtain ⟨f,eq⟩ := store_at e (s := u43) (h.frame.mem p43.frame rfl) p44.frame wr
    (off := 124) (w := BitVec.ofNat 64 g.requested) rfl
  obtain ⟨bank,same,saved⟩ := requestEffects (s := u43) (t := v) e h.bank it.arena eq
  have see : reg u43 .x2 = frameBase a.b := by
    have val : u43.regs.get? .x2 = some (frameBase a.b) := sp
    simp [reg,val]
  have run := r41.append (r42.append (r43))
  simp only [observe,e.width,List.cons_append,List.nil_append,see] at run
  refine ⟨v,?_,⟨⟨?_,f,sp.storeKeep,bank,?_⟩,?_,?_,?_,?_,?_,same⟩,⟨?_,?_⟩,
    makeStage (s := v) e c pend same saved⟩
  · unfold stageLog;rw [e.entry];exact run
  · rw [e.entry];exact p44.pc
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).storeKeep
  · exact (((it.state).regKeep (by decide)).regKeep (by decide)).storeKeep
  · exact (((it.limit).regKeep (by decide)).regKeep (by decide)).storeKeep
  · exact (((it.position).regKeep (by decide)).regKeep (by decide)).storeKeep
  · exact (((it.source).regKeep (by decide)).regKeep (by decide)).storeKeep
  · exact (((it.link).regKeep (by decide)).regKeep (by decide)).storeKeep
  · exact (((d.link.successor).regKeep (by decide)).regKeep (by decide)).storeKeep
  · exact (((d.stop).regKeep (by decide)).regKeep (by decide)).storeKeep

end Quic.SegmentAdd.RISCV64
