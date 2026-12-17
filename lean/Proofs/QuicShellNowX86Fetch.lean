import Expected.QuicShellNowX86
import Proofs.QuicShellNowGeometry
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicDerIntGetX86_64Memory

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 650000

variable {l : Load .windowsX86} {p : Key} {s t u : Cpu} {es : List Event}

abbrev Frame (p : Key) := MemoryFrame (p.changes .x86)

theorem Loaded.slotValue (q : Query) (e : Loaded l p s) (f : Frame p s.mem t.mem) :
    t.mem.readSize .q (p.slot q) = p.api q := by
  refine (MemoryFrame.read64 f _ ?_).trans (e.binding q)
  intro i hi
  exact e.geometry.protectedSlot q _ (offset_in (e.geometry.slot q)
    (show inside (p.slotRegion q) (p.slot q) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)

theorem fetched {base : Address} {bs : List UInt8} (_live : s.ms = none)
    (pc : s.rip = plus base off) (loaded : reads s.mem.read base bs)
    (fit : off + n ≤ bs.length) (i : Instr)
    (dec : decode ((bs.drop off).take n) = some i) :
    fetch s n = some i := by
  have eq : (List.range n).map (fun j => UInt8.ofBitVec (s.mem.read (plus s.rip j))) =
      (bs.drop off).take n := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_take,List.length_drop]
      omega
    · intro j hj hj'
      have lt : j < n := by simpa only [List.length_map,List.length_range] using hj
      simp only [List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
      have loc : plus s.rip j = plus base (off+j) := by
        rw [pc];simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
      rw [loc,loaded (off+j) (by omega)]
  unfold fetch
  rw [eq];exact dec

theorem bodyStep {v : Cpu} (e : Loaded l p s) (f : Frame p s.mem t.mem)
    (off n : Nat) (fit : off + n ≤ (image .x86).code.length) (pos : 0 < n)
    (w : width off = n) (i : Instr)
    (dec : decode (((image .x86).code.drop off).take n) = some i)
    (pc : t.rip = plus p.entry off) (live : t.ms = none)
    (tail : Segment (engine p) p (step i t) es v) :
    Segment (engine p) p t (observe t i :: es) v := by
  have hit : (p.body .x86).Contains t.rip := by
    rw [pc];have ok := e.geometry.code
    exact offset_in ok (show inside (p.body .x86) p.entry (image .x86).code.length from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (show off < (image .x86).code.length by omega)
  have away (q : Query) : t.rip ≠ p.stub q := by
    intro eq
    apply e.geometry.separate q _ hit
    rw [eq]
    refine ⟨Nat.le_refl _,Nat.lt_add_of_pos_right ?_⟩
    change 0 < ((image .x86).native q).stub.length
    cases q <;> decide
  have no : ¬ (t.rip = p.stub .counter ∨ t.rip = p.stub .frequency) := fun h => h.elim (away _) (away _)
  have loaded : reads t.mem.read p.entry (image .x86).code := by
    intro j hj
    exact (f _ (e.geometry.protectedCode _ (.inl (offset_in e.geometry.code
      (show inside (p.body .x86) p.entry (image .x86).code.length from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)))).trans (e.linked.body j hj)
  have read := fetched live pc loaded fit i dec
  have d : (t.rip-p.entry).toNat = off := by
    have valid : p.entry.toNat + (image .x86).code.length ≤ 2^64 := e.geometry.code
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine Segment.step e.geometry (.inl hit) ?_ tail
  simp only [engine,live,Option.isNone_none,if_neg no,d,w,read]
  rfl

theorem bridgeStep (q : Query) {v : Cpu} (e : Loaded l p s) (f : Frame p s.mem t.mem)
    (i : Instr) (dec : decode ((image .x86).native q).stub = some i)
    (pc : t.rip = (p.stub q)) (live : t.ms = none)
    (tail : Segment (engine p) p (step i t) es v) :
    Segment (engine p) p t (observe t i :: es) v := by
  have len : ((image .x86).native q).stub.length = 6 := by cases q <;> rfl
  have loaded : reads t.mem.read (p.stub q) ((image .x86).native q).stub := by
    intro j hj
    exact (f _ (e.geometry.protectedCode _ (.inr ⟨q,(offset_in (e.geometry.stub q)
      (show inside (p.bridge .x86 q) (p.stub q) ((image .x86).native q).stub.length from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)⟩))).trans (e.linked.veneer q j hj)
  have here : t.rip = plus (p.stub q) 0 := by simpa [plus] using pc
  have read := fetched live here loaded (n := 6) (by omega) i (by
    rw [List.drop_zero,← len,List.take_length];exact dec)
  have hit : (p.bridge .x86 q).Contains t.rip := by
    rw [pc]
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < ((image .x86).native q).stub.length by omega)⟩
  refine Segment.step e.geometry (.inr ⟨q,hit⟩) ?_ tail
  have yes : t.rip = p.stub .counter ∨ t.rip = p.stub .frequency := by cases q <;> simp [pc]
  simp only [engine,live,Option.isNone_none,if_pos yes,read]
  rfl

end Quic.ShellNow.X86_64
