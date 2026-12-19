import Proofs.QuicOnLossTimerRISCV64PeriodStart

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

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)

open Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped.RISCV64 (FullContext OutputRAM allOffsets offsets relativeAddress
  BaselineState)

def periodCall (a : Invocation) (s : RAMMachine) : PTOPeriodUncapped.RISCV64.Call :=
  ⟨s,a.b.child .period,a.b.connection,a.b.work .linuxRV,a.b.work .linuxRV + 8,
    a.b.fp .linuxRV,a.b.resume .linuxRV 5⟩

theorem periodWrite (g : Geometry .linuxRV a.b) : canWrite a.b (a.b.work .linuxRV + 8) 8 :=
  ⟨by decide,g.workNext.aligned,.inr g.workNext.write⟩

theorem period_room {i : Nat} (m : i ∈ allOffsets) :
    i % 2 = 0 ∧ i+4 ≤ 102 :=
  (by decide +kernel : ∀ j ∈ allOffsets, j % 2 = 0 ∧ j+4 ≤ 102) i m

theorem period_fetch_scope (z : PeriodEnv a)
    {i : Nat} (m : i ∈ allOffsets) :
    let v := a.b.child .period + BitVec.ofNat 64 i
    let scope := periodScope a.b
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  have fit := (period_room m).2
  refine ⟨.inr ⟨rfl,inside_offset z.valid fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.valid (d := i) (by change i+2 ≤ 102;omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.valid (by change i+2+2 ≤ 102;omega) (by decide)

theorem periodAligned (z : PeriodEnv a) {i : Nat} (m : i ∈ allOffsets) :
    Sail.BitVec.access (relativeAddress (a.b.child .period) i) 0 = 0#1 := by
  have step := (period_room m).1
  have entry := z.aligned
  apply halfword_aligned_of_toNat
  rw [relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem periodRead (g : Geometry .linuxRV a.b)
    {o : Address} (ho : o ∈ [varianceOffset,smoothOffset,delayOffset,countOffset]) :
    canRead a.b (a.b.connection + o) 8 ∧
      periodScope a.b (a.b.connection + o) 8 (.Load .Data) := by
  have cell : ∃ n : Nat, o = BitVec.ofNat 64 n ∧ n+8 ≤ 2520 ∧ n % 8 = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl
    · exact ⟨2280,rfl,by decide,by decide⟩
    · exact ⟨2272,rfl,by decide,by decide⟩
    · exact ⟨2096,rfl,by decide,by decide⟩
    · exact ⟨2296,rfl,by decide,by decide⟩

  obtain ⟨n,rfl,fit,even⟩ := cell
  have valid : (Region.mk a.b.connection 2520).Valid := g.connExtent.2
  have addr : (a.b.connection + BitVec.ofNat 64 n).toNat = a.b.connection.toNat + n :=
    offset_nat valid fit (by decide)
  refine ⟨⟨by decide,?_,.inr (.inl (g.connWord fit))⟩,
    .inl ⟨rfl,.inr (inside_offset valid fit (by decide))⟩⟩
  rw [addr,Nat.add_mod,g.connExtent.1,even]

theorem PeriodStart.context (h : PeriodStart a x s) (e : Loaded load a) (z : PeriodEnv a) :
    ∃ c : FullContext, c.p = periodCall a s ∧ c.map = mapping a s ∧
      c.footprint = z.footprint := by
  let o := periodCall a s
  have g := e.geometry
  have f := h.framed.1.platform
  have w := e.words _ f _ (periodWrite g)
  obtain ⟨tr,rd,unmasked,_⟩ := e.reads s f (a.b.work .linuxRV) 8
    ⟨by decide,g.work.aligned,.inr (.inr g.work.read)⟩
  obtain ⟨misa,supervisor,machine,_⟩ := e.live s f
  have part : ∀ i ∈ offsets, i ∈ allOffsets := by decide +kernel
  have valid : (a.b.child .period).toNat + 102 ≤ 2^64 := z.valid
  have short : (Region.mk (a.b.child .period) 100).Valid := by
    change (a.b.child .period).toNat + 100 ≤ 2^64;omega
  refine ⟨⟨⟨o,mapping a s,z.footprint,periodScope a.b,z.ordinary s f,
    h.pc,h.conn,h.arg,h.out,h.sp,h.link,g.fp_aligned,?_,misa,supervisor,machine,
    w.user,w.mstatus,w.translationMode,g.connExtent,⟨g.work.aligned,g.work.fit⟩,
    ⟨g.workNext.aligned,g.workNext.fit⟩,short,?_,g.connStack g.work,g.connStack g.workNext,
    fun i m => periodAligned z (part i m),fun i m => period_fetch_scope z (part i m),
    fun i m => z.fetch s f i (part i m),
    .inl ⟨rfl,.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,⟨a.physical _,tr,rd⟩,unmasked⟩,
    fun _ m => periodAligned z m,fun _ m => period_fetch_scope z m,z.fetch s f,
    fun _ ho => (periodRead g ho).2,?_,?_⟩,rfl,rfl,rfl⟩
  · change Sail.BitVec.access (a.b.resume .linuxRV 5) 0 = 0#1
    unfold Buffers.resume
    rw [e.entry]
    exact address_aligned e _ (by decide +kernel)
  · apply apart_regions (subvalid g.state g.connection) short
    intro v hc hv
    apply z.state v (submem g.connection hc)
    change (a.b.child .period).toNat ≤ v.toNat ∧
      v.toNat < (a.b.child .period).toNat + 102
    simp only [Region.Contains] at hv
    omega
  · intro off ho
    obtain ⟨ct,cr,_⟩ := e.reads _ f _ _ (periodRead g ho).1
    exact ⟨a.physical _,ct,cr⟩
  · intro off ho
    exact (e.reads _ f _ _ (periodRead g ho).1).2.2.1

theorem PeriodStart.grant (h : PeriodStart a x s) (e : Loaded load a) (z : PeriodEnv a) :
    ∃ (q : PTOPeriodUncapped.Registered.Load .linuxRV) (c : FullContext) (o : OutputRAM c),
      c.p = periodCall a s ∧ c.map = mapping a s ∧
      o.physical = a.physical (a.b.work .linuxRV + 8) ∧
      PTOPeriodUncapped.RISCV64.model.entry q ⟨c,o,s⟩ := by
  obtain ⟨q,base,ret,call⟩ := e.bound.period_linked e.geometry (h.image e)
  obtain ⟨c,pc,map,fp⟩ := h.context e z
  have g := e.geometry
  have f := h.framed.1.platform
  have whole := g.code_apart z.valid z.stack
  let o : OutputRAM c :=
    ⟨a.physical (a.b.work .linuxRV + 8),by rw [pc,fp];exact z.words s f,by
      rw [pc];exact e.words _ f _ (periodWrite g),by
      intro i hi
      rw [fp,← e.writeLinear _ _ (periodWrite g) _ hi]
      exact z.reserve i hi,by
      rw [pc];exact g.work_apart,by
      rw [pc]
      intro i hi j hj
      exact whole i (Nat.lt_of_lt_of_le hi (by change 100 ≤ 102;decide)) j hj⟩
  refine ⟨q,c,o,pc,map,rfl,?_⟩
  change s = c.p.entry ∧ c.p.base = q.base ∧ c.p.target = q.returnPC ∧
    PTOPeriodUncapped.Registered.LoadedCall q (fun a => mappedBytes c.map a 1) c.p.outPtr ∧
    mappedBytes c.map (c.p.base + 100) 2 = 0x0013#16 ∧
    PTOPeriodUncapped.apart c.p.base (PTOPeriodUncapped.RISCV64.bytes.length + 2) c.p.outPtr 8 ∧
    c.p.base.toNat + PTOPeriodUncapped.RISCV64.bytes.length + 2 ≤ 2^64
  rw [pc,map,Nat.add_assoc]
  exact ⟨rfl,base.symm,ret.symm,call,z.tail s f,whole,z.valid⟩

end Quic.OnLossTimer.RISCV64
