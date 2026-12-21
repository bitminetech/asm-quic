import Proofs.QuicOnAckRISCV64RecordCode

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

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {k : Pass} {i : Address}

theorem record_fetch_room {i : Nat} (member : i ∈ RecordAt.RISCV64.offsets) :
    i % 2 = 0 ∧ i+4 ≤ 44 :=
  (by decide +kernel : ∀ j ∈ RecordAt.RISCV64.offsets, j % 2 = 0 ∧ j+4 ≤ 44) i member

theorem record_fetch_scope (z : RecordImage a)
    {i : Nat} (member : i ∈ RecordAt.RISCV64.offsets) :
    let v := a.b.child .recordAt + BitVec.ofNat 64 i
    let scope := recordRAMScope a.b
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  have fit := (record_fetch_room member).2
  refine ⟨.inr ⟨rfl,inside_offset z.padded fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.padded (d := i) (by change i+2 ≤ 44; omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.padded (by change i+2+2 ≤ 44;omega) (by decide)

def recordCall (a : Invocation) (s : RAMMachine) (k : Pass) : RecordAt.RISCV64.CallState :=
  let u := mapping a s
  let v := a.b.connection
  ⟨s,a.b.child .recordAt,v,recordIn .linuxRV a.b,recordOut .linuxRV a.b,
    mappedBytes u (v+2192) 8,mappedBytes u (v+2208) 8,mappedBytes u (v+2200) 8,
    mappedBytes u (recordIn .linuxRV a.b) 8,a.physical (recordOut .linuxRV a.b),resume a.b k.call⟩

def recordValues (a : Invocation) (s : RAMMachine) :=
  let u := mapping a s
  let v := a.b.connection
  RecordAt.Registered.Input.mk (mappedBytes u (v+2192) 8) (mappedBytes u (v+2200) 8)
    (mappedBytes u (v+2208) 8) (mappedBytes u (recordIn .linuxRV a.b) 8)

def recordState (c : RecordAt.RISCV64.Context) (s : RAMMachine) : RecordAt.RISCV64.State := ⟨c,s⟩

theorem AtRecord.context (h : AtRecord (origin := origin) a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) :
    ∃ c : RecordAt.RISCV64.Context, c.p = recordCall a s k ∧ c.mapping = mapping a s ∧
      c.stack = childSP .linuxRV a.b := by
  let o := recordCall a s k
  have g := e.geometry
  have frame := h.frame.platform
  have ctl := e.live s frame
  have w := e.words s frame _ (h.writable e)
  have inp := subinside (Geometry.scratchStack _ _) g.recordInHit
  have al : (recordIn .linuxRV a.b).toNat%8 = 0 :=
    g.cellAlign (d := 160) (by decide) (by decide)
  have ok : canRead a.b (recordIn .linuxRV a.b) 8 :=
    ⟨by decide,al,.inr (.inr (.inr inp))⟩
  obtain ⟨tr,rd,unmasked,_⟩ := e.reads s frame _ _ ok
  have fit : (Quic.Baseline.Region.mk o.pc 42).Valid :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 42 ≤ 44) _) z.padded
  have area (v : Address) (off : v = 2208 ∨ v = 2200 ∨ v = 2192) :
      (o.input+v).toNat%8 = 0 ∧ inside a.b.state (o.input+v) 8 := by
    rcases off with rfl|rfl|rfl
    · exact ⟨g.connAligned (d := 2208) (by decide) (by decide),g.connHit (d := 2208) (by decide) (by decide)⟩
    · exact ⟨g.connAligned (d := 2200) (by decide) (by decide),g.connHit (d := 2200) (by decide) (by decide)⟩
    · exact ⟨g.connAligned (d := 2192) (by decide) (by decide),g.connHit (d := 2192) (by decide) (by decide)⟩
  have load (v : Address) (off : v = 2208 ∨ v = 2200 ∨ v = 2192) : canRead a.b (o.input+v) 8 :=
    ⟨by decide,(area v off).1,.inl (area v off).2⟩
  have fields : let x := recordValues a s
                RecordAt.RingLayout x.ringBase x.head x.capacity x.index := by
    rw [show recordValues a s = recordInput a.b m i from h.input e];exact scan.layout
  have txt (j : Nat) (hj : j < 44) : (recordText a.b).Contains (o.pc + BitVec.ofNat 64 j) :=
    offset_in z.padded (show inside (recordText a.b) o.pc 44 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj
  refine ⟨⟨o,mapping a s,z.footprint,recordRAMScope a.b,
    z.ordinary s frame,z.words s frame,h.reserved e z,h.pcEq,h.conn,h.arg,h.out,h.link,
    childSP .linuxRV a.b,h.sp,g.nested_aligned,?_,ctl.1,ctl.2.1,ctl.2.2.1,
    w.user,w.mstatus,w.translationMode,al,g.recordConn.2,(h.writable e).2.1,
    g.recordConn.1,subvalid g.scratch g.recordInHit,subvalid g.scratch g.recordOutHit,fit,
    fun j hj => e.readable _ (.inl (offset_in g.state g.connRegion (show j < 2520 by omega))),
    fun _ hi => e.readable _ (.inr (.inr (.inr (offset_in g.stack inp hi)))),
    fun j hj => z.executable _ (txt j (Nat.lt_trans hj (by decide))),
    fun _ _ hi hj => g.outConn hi hj,fun _ _ hi hj => g.outIndex hi hj,
    ?_,?_,fun _ m => record_fetch_scope z m,z.fetch s frame,?_,?_,?_,
    .inl ⟨rfl,.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,⟨a.physical _,tr,rd⟩,unmasked,rfl,rfl,rfl,
    fields,rfl,w⟩,rfl,rfl,rfl⟩
  · change Sail.BitVec.access (resume a.b k.call) 0 = 0#1
    rw [resume,e.located.entry]
    exact address_aligned e (callOffset k.call+4) (by cases k <;> decide)
  · intro i j hi hj eq
    change recordOut .linuxRV a.b + BitVec.ofNat 64 i = o.pc + BitVec.ofNat 64 j at eq
    have hit := offset_in g.scratch g.recordOutHit hi
    rw [eq] at hit
    exact (z.fixed _ (txt j (Nat.lt_trans hj (by decide)))).2 hit
  · intro i member
    have step := (record_fetch_room member).1
    have entry : o.pc.toNat % 4 = 0 := z.aligned
    apply halfword_aligned_of_toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro v off
    exact .inl ⟨rfl,.inr (area v off).2⟩
  · intro v off
    obtain ⟨translate,read,_⟩ := e.reads s frame _ _ (load v off)
    exact ⟨a.physical _,translate,read⟩
  · intro v off
    exact (e.reads s frame _ _ (load v off)).2.2.1

theorem AtRecord.entry (h : AtRecord (origin := origin) a m slots k i s) (e : Loaded l a) (z : RecordImage a)
    (scan : Scannable a.b m i) :
    ∃ c : RecordAt.RISCV64.Context, c.p = recordCall a s k ∧ c.mapping = mapping a s ∧
      c.stack = childSP .linuxRV a.b ∧
      RecordAt.RISCV64.LoadedEntry (a.calls (k.call.index .linuxRV)) (recordState c s) := by
  obtain ⟨c,call,map,stack⟩ := h.context e z scan
  obtain ⟨link,hit,sep⟩ := h.linked e
  have pos := scan.position
  rw [← show recordValues a s = recordInput a.b m i from h.input e] at pos
  have execute (j : Nat) (hj : j < 44) : a.executable (a.b.child .recordAt + BitVec.ofNat 64 j) :=
    z.executable _ (offset_in z.padded
      (show inside (recordText a.b) (a.b.child .recordAt) 44 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)
  refine ⟨c,call,map,stack,?_⟩
  constructor <;> try simp only [RecordAt.RISCV64.inputWords,recordState,call,map]
  · rfl
  · exact (recordTarget k e).symm
  · exact z.aligned
  · exact pos
  · exact resume_eq e k.call
  · exact link
  · exact subvalid e.geometry.code hit
  · exact fun j hj => e.executable _ (offset_in e.geometry.code hit hj)
  · exact sep
  · exact z.padded
  · exact fun _ out src => (z.fixed _ src).2 (submem e.geometry.recordOutHit out)
  · exact ⟨execute 42 (by decide),execute 43 (by decide)⟩
  · exact z.padding _ h.frame.platform

end Quic.OnAck.RISCV64
