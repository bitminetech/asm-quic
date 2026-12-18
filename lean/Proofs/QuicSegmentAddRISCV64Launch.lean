import Proofs.QuicSegmentAddRISCV64Call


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


def launchLog (b : Buffers) : List Event :=
  [⟨b.entry + 126,2,[]⟩,
   ⟨b.entry + 128,4,[]⟩,
   ⟨b.entry + 130,2,[]⟩,
   ⟨b.entry + 132,4,[]⟩]

theorem launchScope (e : Loaded load a) :
    Scoped .linuxRV a.b (launchLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 126) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 130) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

set_option maxHeartbeats 540000 in
theorem launch (e : Loaded load a) {m : Bytes} {g : Gap} (d : Packed a s m g) :
    ∃ t, Runs a (launchLog a.b) s t ∧ InCall a t m g := by
  have it := d.iter
  have h := it.active
  have p44 : At (a := a) load s 126 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs44 : HasWord s 25 (a.b.state) := it.state
  obtain ⟨r44,p45⟩ := one_add e p44 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs44 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r44 p45
  let u45 := regStep load.actualEntry 126 s 10 (a.b.state)
  change At (a := a) load u45 128 at p45
  have lhs45 : HasWord u45 2 (frameBase a.b) := (h.stack).regKeep (by decide)
  obtain ⟨r45,p46⟩ := one_addi e p45 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs45 112 rfl
  let u46 := regStep load.actualEntry 128 u45 11 (frameBase a.b + 112)
  change At (a := a) load u46 130 at p46
  have lhs46 : HasWord u46 2 (frameBase a.b) := ((h.stack).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r46,p47⟩ := one_addi e p46 (by decide) (src := 2) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs46 120 rfl
  let u47 := regStep load.actualEntry 130 u46 12 (frameBase a.b + 120)
  change At (a := a) load u47 132 at p47
  let t := callStep load.actualEntry 132 a.b.alloc u47
  obtain ⟨r47,dest,frame,link⟩ := one_call e p47 (by decide) rfl
    (-42244) rfl _ (alloc_target e) (alloc_aligned e)
  have run := r44.append (r45.append (r46.append (r47)))
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨t,?_,⟨h.frame.mem frame rfl,?_,dest,link,?_,?_,?_⟩,d.stage,h.bank,
    ⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold launchLog;rw [e.entry];exact run
  · exact ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact (((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · rw [requestAddr]
    exact ((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  · rw [outputAddr]
    have got : HasWord u47 12 (frameBase a.b + 120) := word_set (validReg _ (by decide)) _
    exact got.callKeep (by decide)
  · exact ((((d.locals.successor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((d.locals.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((it.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((it.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((it.position).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((it.source).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  · exact ((((it.link).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)

end Quic.SegmentAdd.RISCV64
