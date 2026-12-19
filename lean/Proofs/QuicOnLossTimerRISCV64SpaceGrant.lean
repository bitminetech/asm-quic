import Proofs.QuicOnLossTimerRISCV64SpaceSite
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

open Quic.RISCV64.WordRAM

def spaceCall (a : Invocation) (k : Lookup) (x : Address) (s : RAMMachine) :
    Space.RISCV64.CallState :=
  ⟨s,a.b.child .space,a.b.pnInput .linuxRV,a.b.pnOutput .linuxRV,
    a.physical (a.b.pnOutput .linuxRV),x,a.b.resume .linuxRV k.index⟩

theorem outputScope (e : Loaded load a) :
    canWrite a.b (a.b.pnOutput .linuxRV) 8 :=
  ⟨by decide,e.geometry.pnOutput.aligned,Or.inr e.geometry.pnOutput.write⟩

theorem outputSeparate (e : Loaded load a) (z : SpaceEnv a) :
    ∀ i < 8, ¬ z.footprint (a.physical (a.b.pnOutput .linuxRV) + BitVec.ofNat 64 i).toNat := by
  intro i hi
  rw [← e.writeLinear _ _ (outputScope e) _ hi]
  exact z.reserve _ hi

theorem space_fetch_room {i : Nat} (member : i ∈ Space.RISCV64.offsets) :
    i % 2 = 0 ∧ i+4 ≤ 22 :=
  (by decide +kernel : ∀ j ∈ Space.RISCV64.offsets, j % 2 = 0 ∧ j+4 ≤ 22) i member

theorem space_fetch_scope (z : SpaceEnv a)
    {i : Nat} (member : i ∈ Space.RISCV64.offsets) :
    let v := a.b.child .space + BitVec.ofNat 64 i
    let scope := spaceScope a.b
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  have fit := (space_fetch_room member).2
  refine ⟨.inr ⟨rfl,inside_offset z.padded fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.padded (d := i) (by change i+2 ≤ 22; omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.padded (by change i+2+2 ≤ 22;omega) (by decide)


theorem SpaceStart.context (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    ∃ c : Space.RISCV64.Context, c.p = spaceCall a k x s ∧ c.mapping = mapping a s ∧
      c.stack = a.b.fp .linuxRV := by
  let o := spaceCall a k x s
  have g := e.geometry
  have f := h.framed.1.platform
  have w := e.words _ f _ (outputScope e)
  obtain ⟨tr,rd,unmasked,_⟩ := e.reads s f (a.b.pnInput .linuxRV) 8
    ⟨by decide,g.pnInput.aligned,.inr (.inr g.pnInput.read)⟩
  obtain ⟨misa,supervisor,machine,_⟩ := e.live s f
  refine ⟨⟨o,mapping a s,z.footprint,spaceScope a.b,
    z.ordinary s f,z.words s f,outputSeparate e z,h.pc,h.arg,h.out,h.link,
    a.b.fp .linuxRV,h.sp,g.fp_aligned,?_,misa,supervisor,machine,w.user,w.mstatus,w.translationMode,
    g.pnInput.aligned,g.pnOutput.aligned,g.pnInput.fit,g.pnOutput.fit,z.valid,fun _ _ => trivial,fun _ _ => trivial,
    g.pn_distinct,g.pn_separate z.stack,?_,fun _ m => space_fetch_scope z m,z.fetch s f,
    .inl ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩,⟨a.physical _,tr,rd⟩,unmasked,h.index.symm,w⟩,rfl,rfl,rfl⟩
  · change Sail.BitVec.access (a.b.resume .linuxRV k.index) 0 = 0#1
    unfold Buffers.resume
    rw [e.entry]
    exact address_aligned e _ (by cases k <;> decide +kernel)
  · intro i member
    have step := (space_fetch_room member).1
    have entry : o.pc.toNat % 4 = 0 := z.aligned
    apply halfword_aligned_of_toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem SpaceStart.grant (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    ∃ c : Space.RISCV64.Context, c.p = spaceCall a k x s ∧ c.mapping = mapping a s ∧
      c.stack = a.b.fp .linuxRV ∧ Space.RISCV64.Entry (a.calls k.index) (pnState c s) := by
  obtain ⟨c,call,map,stack⟩ := h.context e z
  refine ⟨c,call,map,stack,?_⟩
  constructor <;> simp only [pnState,call,map]
  · rfl
  · exact (e.bound.lookup k).symm
  · exact z.aligned
  · change Space.Registered.validIndex (mappedBytes (mapping a s) (a.b.pnInput .linuxRV) 8)
    rw [h.index];exact h.valid
  · exact (e.bound.returning k).symm
  · exact h.linked e

theorem SpaceStart.total (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    ∃ es t, SpaceRun a (a.calls k.index) s es t := by
  obtain ⟨c,call,map,_,entry⟩ := h.grant e z
  obtain ⟨t,run⟩ := Space.RISCV64.linux_equal.terminationAndBounds.1
    (a.calls k.index) (pnState c s) entry
  refine ⟨_,t.machine,c,map,?_,entry,rfl,run.2.1,run.2.2⟩
  rw [call];rfl

end Quic.OnLossTimer.RISCV64
