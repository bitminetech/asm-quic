import Proofs.QuicOnAckRISCV64AtSample

noncomputable section
namespace Quic.OnAck.RISCV64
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

variable {slots : List (Nat × Address)} {v w : Address}

open Quic.RTTSample.RISCV64 (WriteOffset Context)
open Quic.Baseline (Region)

theorem estimatorWrite (e : Loaded l a) {d : Address} (hit : WriteOffset d) :
    canWrite a.b (a.b.connection+d) 8 := by
  have g := e.geometry
  rcases hit with rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,g.connAligned (d := 2256) (by decide) (by decide),
      .inl (g.connHit (d := 2256) (by decide) (by decide))⟩
  · exact ⟨by decide,g.connAligned (d := 2288) (by decide) (by decide),
      .inl (g.connHit (d := 2288) (by decide) (by decide))⟩
  · exact ⟨by decide,g.connAligned (d := 2264) (by decide) (by decide),
      .inl (g.connHit (d := 2264) (by decide) (by decide))⟩
  · exact ⟨by decide,g.connAligned (d := 2272) (by decide) (by decide),
      .inl (g.connHit (d := 2272) (by decide) (by decide))⟩
  · exact ⟨by decide,g.connAligned (d := 2280) (by decide) (by decide),
      .inl (g.connHit (d := 2280) (by decide) (by decide))⟩

theorem estimatorDisjoint (e : Loaded l a) {d f : Address}
    (left : WriteOffset d) (right : WriteOffset f) (diff : d ≠ f) :
    RTTSample.Apart (a.physical (a.b.connection+d)) 8 (a.physical (a.b.connection+f)) 8 := by
  intro i hi j hj same
  rw [← e.writeLinear _ _ (estimatorWrite e left) i hi,
      ← e.writeLinear _ _ (estimatorWrite e right) j hj] at same
  have eq := e.writeInjective _ _ _ (estimatorWrite e left) i hi same
  rw [BitVec.add_assoc,BitVec.add_assoc] at eq
  have bounds (off : Address) (h : WriteOffset off) :
      off.toNat % 8 = 0 ∧ off.toNat < 2520 := by
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  have h1 := bounds d left
  have h2 := bounds f right
  apply diff
  have sum : d + BitVec.ofNat 64 i = f + BitVec.ofNat 64 j := by bv_omega
  rw [← BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at sum
  rw [← BitVec.toNat_inj]
  omega

theorem samplePC (z : SampleImage a) (i : Nat) (mem : i ∈ RTTSample.RISCV64.offsets) :
    Sail.BitVec.access (a.b.child .rtt + BitVec.ofNat 64 i) 0 = 0#1 := by
  have ok : RTTSample.RISCV64.offsets.all (fun j => j%2 == 0) = true := by decide
  have even := beq_iff_eq.mp (List.all_eq_true.mp ok i mem)
  apply halfword_aligned_of_toNat
  have := z.aligned
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

def AtSample.context (h : AtSample a m slots v w s) (e : Loaded l a) (z : SampleImage a) :
    Context := by
  have g := e.geometry
  have fr := h.frame.platform
  have live := e.live _ fr
  have sub : inside ⟨a.b.child .rtt,184⟩ (a.b.child .rtt) 182 :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (by change 182 ≤ 184;decide) _⟩
  have valid := subvalid z.valid sub
  refine {
    p := sampleCall a s
    map := mapping a s
    footprint := z.footprint
    physical := fun d => a.physical (a.b.connection+d)
    physicalRead := a.physical
    firstBacking := rfl
    minimumBacking := rfl
    smoothedBacking := rfl
    varianceBacking := rfl
    protectReadOnly := z.protect
    pc := h.pc
    conn := h.args.conn
    latest := h.args.latest
    delay := h.args.delay
    clock := h.args.now
    sp := h.sp
    ra := h.link
    stack := g.nested_aligned
    target := ?_
    misa := live.1
    supervisor := live.2.1
    machine := live.2.2.1
    privilege := live.2.2.2.1
    mstatus := by
      obtain ⟨status,_,value,mprv,_⟩ := e.translation _ fr.regs
      exact ⟨status,value,mprv⟩
    mode := ?_
    stateExtent := g.sampleState
    latestExtent := g.sampleLatest
    delayExtent := g.sampleDelay
    nowExtent := g.sampleClock
    codeExtent := valid
    separateCode := g.sampleApart valid (fun _ hit => (z.fixed _ (submem sub hit)).1)
    separateLatest := g.sampleStack (g.frameWord (off := 128) (by decide) (by decide))
    separateDelay := g.sampleStack (g.frameWord (off := 136) (by decide) (by decide))
    separateNow := g.clockApart
    codeAligned := samplePC z
    fetch := z.fetch s fr
    load := z.load s fr
    store := z.store s fr
    physicalSeparate := z.reserve
    distinctWords := fun _ _ hl hr diff => estimatorDisjoint e hl hr diff
  }
  · change Sail.BitVec.access (resume a.b .sample) 0 = 0#1
    rw [resume,e.located.entry]
    exact address_aligned e _ (by decide)
  · intro t controls
    obtain ⟨_,mode,_,_,run⟩ := e.translation t (fun r hr =>
      (fr.regs r hr).trans (controls r (fun tmp => hr (.inl (.inl tmp)))))
    exact ⟨mode,run⟩

theorem AtSample.entry (h : AtSample a m slots v w s) (e : Loaded l a) (z : SampleImage a) :
    RTTSample.RISCV64.LoadedEntry (a.calls (Call.sample.index .linuxRV)) (h.context e z) :=
  ⟨Call.sample.target e.located,z.aligned,h.linked e,z.padding s h.frame.platform,resume_eq e .sample⟩

end Quic.OnAck.RISCV64
