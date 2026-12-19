import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossRISCV64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RecordCert
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

open Quic.RISCV64.WordRAM

theorem RecordStart.context (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ c : RecordAt.RISCV64.Context, c.p = recordCall a s ∧ c.mapping = mapping a s ∧
      c.stack = frame (buffers a) := by
  let p := buffers a
  let o := recordCall a s
  have g := e.geometry
  have pc : o.pc = (d.load .record).actualEntry := (destination (bound_calls e d) .record).symm
  have w := h.writeGrant e
  obtain ⟨tr,rd,unmasked,_⟩ := e.loads s h.fixed (p.work .linuxRV) 8
    ⟨by decide,g.work_align e.stackAligned,.inr (.inr (g.stack_read g.index_area))⟩
  have fit : (Region.mk o.pc 42).Valid := by
    rw [pc]
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 42 ≤ 44) _) z.valid
  have load (v : Address) (off : v = 2208 ∨ v = 2200 ∨ v = 2192) :
      canRead p (o.input+v) 8 :=
    ⟨by decide,(record_load_area e v off).1,.inl (record_load_area e v off).2⟩
  refine ⟨⟨o,mapping a s,z.footprint,recordScope p (d.load .record),
    z.ordinary s h.fixed,z.words s h.fixed,h.outputSeparate e z,h.pc,h.conn,h.input_ptr,h.output_ptr,h.link,
    frame p,h.sp,g.frame_align e.stackAligned,?_,?_,?_,?_,w.user,w.mstatus,w.translationMode,
    g.work_align e.stackAligned,a.input.conn_align g,g.lookup_align e.stackAligned,
    a.input.conn_valid g,g.index_valid,g.lookup_valid,fit,fun _ _ => trivial,fun _ _ => trivial,
    fun _ _ => trivial,fun _ _ hi hj => a.input.lookup_conn g hi hj,fun _ _ hi hj => g.lookup_index hi hj,
    ?_,?_,fun _ m => record_fetch_scope e z m,?_,?_,?_,?_,
    .inl ⟨rfl,.inl ⟨Nat.le_refl _,Nat.le_refl _⟩⟩,⟨a.physical _,tr,rd⟩,unmasked,?_,rfl,rfl,
    (h.lookup e valid atSlot).layout,rfl,w⟩,rfl,rfl,rfl⟩
  · change Sail.BitVec.access (linkPC (buffers a) .record) 0 = 0#1
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · exact (h.fixed.1 .misa (by unfold volatileReg; decide)).symm.trans z.misa
  · exact (h.fixed.1 .senvcfg (by unfold volatileReg; decide)).symm.trans z.supervisor
  · exact (h.fixed.1 .menvcfg (by unfold volatileReg; decide)).symm.trans z.machine
  · intro i j hi hj eq
    change p.lookupOut .linuxRV + BitVec.ofNat 64 i = o.pc + BitVec.ofNat 64 j at eq
    rw [pc] at eq
    have hit := g.lookup_byte hi
    rw [eq] at hit
    exact g.lookup_separate z.stack _ hit (offset_in z.valid
      (show inside (recordCode (d.load .record)) (d.load .record).actualEntry 44 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) (Nat.lt_trans hj (by decide)))
  · intro i member
    have step := (record_fetch_room member).1
    have entry : o.pc.toNat % 4 = 0 := record_aligned e
    apply halfword_aligned_of_toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [pc];exact z.fetch _ h.fixed
  · intro v off
    exact .inl ⟨rfl,.inr (record_load_area e v off).2⟩
  · intro v off
    obtain ⟨translate,read,_⟩ := e.loads s h.fixed _ _ (load v off)
    exact ⟨a.physical _,translate,read⟩
  · intro v off
    exact (e.loads s h.fixed _ _ (load v off)).2.2.1
  · change mappedBytes (mapping a s) (workWord p 0) 8 = mappedBytes (mapping a s) (p.work .linuxRV) 8
    rw [work_base]

theorem RecordStart.admit (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ c : RecordAt.RISCV64.Context, c.p = recordCall a s ∧ c.mapping = mapping a s ∧
      c.stack = frame (buffers a) ∧ RecordAt.RISCV64.LoadedEntry (d.load .record) (recordState c s) := by
  obtain ⟨c,call,map,stack⟩ := h.context e z valid atSlot
  have pc : (recordCall a s).pc = (d.load .record).actualEntry :=
    (destination (bound_calls e d) .record).symm
  have site := h.window (d := d) e
  refine ⟨c,call,map,stack,?_⟩
  constructor <;> try simp only [RecordAt.RISCV64.inputWords,recordState,call,map]
  · rfl
  · exact pc
  · exact record_aligned e
  · have input : RecordAt.RISCV64.inputWords (recordState c s) = recordWords a s := by
      simp only [RecordAt.RISCV64.inputWords,recordState,call,map,recordCall,work_base];rfl
    have pos := (h.lookup e valid atSlot).position
    rw [← input] at pos
    simpa only [RecordAt.RISCV64.inputWords,recordState,call,map] using pos
  · exact (continuation_eq (bound_calls e d) .record).symm
  · exact h.linked e
  · exact site.1
  · exact fun _ _ => trivial
  · exact site.2
  · rw [pc];exact z.valid
  · rw [pc];exact e.geometry.lookup_separate z.stack
  · exact ⟨trivial,trivial⟩
  · rw [pc];exact z.padding _ h.fixed

end Quic.DetectLoss.Machine.RISCV64
