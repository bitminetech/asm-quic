import Proofs.QuicOnAckRISCV64SpaceCode

noncomputable section
namespace Quic.OnAck.RISCV64
variable {prior : Quic.RISCV64.LinuxRAM.RAMMachine}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {k : SpaceID}

theorem space_fetch_room {i : Nat} (member : i ∈ Space.RISCV64.offsets) :
    i % 2 = 0 ∧ i+4 ≤ 22 :=
  (by decide +kernel : ∀ j ∈ Space.RISCV64.offsets, j % 2 = 0 ∧ j+4 ≤ 22) i member

theorem space_fetch_scope (z : SpaceImage a)
    {i : Nat} (member : i ∈ Space.RISCV64.offsets) :
    let v := a.b.child .space + BitVec.ofNat 64 i
    let scope := spaceRAMScope a.b
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  have fit := (space_fetch_room member).2
  refine ⟨.inr ⟨rfl,inside_offset z.padded fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.padded (d := i) (by change i+2 ≤ 22; omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.padded (by change i+2+2 ≤ 22;omega) (by decide)

def spaceCall (a : Invocation) (s : RAMMachine) (k : SpaceID) : Space.RISCV64.CallState :=
  ⟨s,a.b.child .space,spaceIn .linuxRV a.b,spaceOut .linuxRV a.b,
    a.physical (spaceOut .linuxRV a.b),k.value,resume a.b k.call⟩

def pnState (c : Space.RISCV64.Context) (s : RAMMachine) : Space.RISCV64.State := ⟨c,s⟩

theorem AtSpace.context (h : AtSpace (origin := prior) a m slots k s) (e : Loaded l a) (z : SpaceImage a) :
    ∃ c : Space.RISCV64.Context, c.p = spaceCall a s k ∧ c.mapping = mapping a s ∧
      c.stack = childSP .linuxRV a.b := by
  let o := spaceCall a s k
  have g := e.geometry
  have frame := h.frame.platform
  have ctl := e.live s frame
  have w := e.words s frame _ (h.writable e)
  have inp := subinside (Geometry.scratchStack _ _) g.spaceInHit
  have al : (spaceIn .linuxRV a.b).toNat%8 = 0 :=
    g.cellAlign (d := 176) (by decide) (by decide)
  have ok : canRead a.b (spaceIn .linuxRV a.b) 8 :=
    ⟨by decide,al,.inr (.inr (.inr inp))⟩
  obtain ⟨tr,rd,unmasked,_⟩ := e.reads s frame _ _ ok
  have extent : (spaceText a.b).Valid := by
    have padded := z.padded
    change (a.b.child .space).toNat + 22 ≤ 2^64 at padded
    change (a.b.child .space).toNat + 20 ≤ 2^64
    omega
  refine ⟨⟨o,mapping a s,z.footprint,spaceRAMScope a.b,
    z.ordinary s frame,z.words s frame,h.reserved e z,h.pcEq,h.arg,h.out,h.link,
    childSP .linuxRV a.b,h.sp,g.nested_aligned,?_,ctl.1,ctl.2.1,ctl.2.2.1,
    w.user,w.mstatus,w.translationMode,al,(h.writable e).2.1,
    subvalid g.scratch g.spaceInHit,subvalid g.scratch g.spaceOutHit,extent,
    fun _ hi => e.readable _ (.inr (.inr (.inr (offset_in g.stack inp hi)))),?_,
    g.spaceSeparate,?_,?_,fun _ m => space_fetch_scope z m,z.fetch s frame,.inl ⟨rfl,rfl,rfl⟩,
    ⟨a.physical _,tr,rd⟩,unmasked,(h.index e).symm,w⟩,rfl,rfl,rfl⟩
  · change Sail.BitVec.access (resume a.b k.call) 0 = 0#1
    rw [resume,e.located.entry]
    exact address_aligned e (callOffset k.call+4) (by cases k <;> decide)
  · exact fun _ hi => z.executable _ (offset_in extent
      (show inside (spaceText a.b) (a.b.child .space) 20 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)
  · intro v hv hit
    exact (z.fixed _ hit).2 (submem g.spaceOutHit hv)
  · intro i member
    have step := (space_fetch_room member).1
    have entry : o.pc.toNat % 4 = 0 := z.aligned
    apply halfword_aligned_of_toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem AtSpace.entry (h : AtSpace (origin := prior) a m slots k s) (e : Loaded l a) (z : SpaceImage a) :
    ∃ c : Space.RISCV64.Context, c.p = spaceCall a s k ∧ c.mapping = mapping a s ∧
      c.stack = childSP .linuxRV a.b ∧
      Space.RISCV64.Entry (a.calls (k.call.index .linuxRV)) (pnState c s) := by
  obtain ⟨c,call,map,stack⟩ := h.context e z
  refine ⟨c,call,map,stack,?_⟩
  constructor <;> simp only [pnState,call,map]
  · rfl
  · exact (spaceTarget k e).symm
  · exact z.aligned
  · change Space.Registered.validIndex (mappedBytes (mapping a s) (spaceIn .linuxRV a.b) 8)
    rw [h.index e]
    unfold Space.Registered.validIndex
    cases k <;> decide
  · exact resume_eq e k.call
  · exact h.linked e

end Quic.OnAck.RISCV64
