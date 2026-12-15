import Proofs.QuicDropSpaceRecordsX86Walk
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

def Call.key (c : Call os) := c.a.key

theorem Call.stackEq (c : Call os) : c.l.stack = stack c.a.b := by
  rw [c.valid.stack]
  have eq (b : Buffers) (os : OS) : b.stack os.profile = stack b := by cases os <;> rfl
  exact eq _ _

theorem Call.frameEq (c : Call os) : c.a.b.frame os.profile = scratch c.a.b := by
  have eq (b : Buffers) (os : OS) : b.frame os.profile = scratch b := by cases os <;> rfl
  exact eq _ _

theorem Call.fs (c : Call os) : (stack c.a.b).Valid := c.stackEq ▸ c.valid.layout.stackValid
theorem Call.fi (c : Call os) : c.a.b.input.Valid := c.valid.input ▸ c.valid.layout.inputValid
theorem Call.noAlias (c : Call os) : c.a.b.ram.Disjoint (stack c.a.b) := by
  rw [← c.valid.state,← c.stackEq]
  exact c.valid.layout.stackSeparate

theorem Call.reqSeparate (c : Call os) : c.a.b.input.Disjoint (stack c.a.b) := by
  rw [← c.valid.input,← c.stackEq]
  exact c.valid.layout.inputSeparate

theorem Call.low (c : Call os) : 112 ≤ c.a.b.sp.toNat := by
  have eq (os : OS) : stackLimit os.profile - os.profile.stack = 112 := by cases os <;>rfl
  have h := c.valid.low
  rw [eq] at h
  exact h

theorem Call.fpNat (c : Call os) : (fp c.key).toNat = c.a.b.sp.toNat-112 := by
  change (c.a.b.sp-112).toNat = _
  rw [BitVec.toNat_sub]
  change (2^64-112+c.a.b.sp.toNat)%2^64 = _
  have := c.low
  have := c.a.b.sp.isLt
  omega

theorem Call.fpAlign (c : Call os) : (fp c.key).toNat % 16 = 8 := by
  rw [c.fpNat]
  have := c.aligned
  have := c.low
  omega

theorem Call.slot (c : Call os) {i : Nat} (hi : i+8 ≤ 120) :
    Fits (stack c.a.b) (addr (fp c.key) i) 8 := fits c.fs hi (by decide)

theorem Call.fitsRAM (c : Call os) {j : Nat} (hj : j+8 ≤ c.a.b.extent) :
    Fits c.a.b.ram (offset c.a.b.state j) 8 := fits c.valid.ext hj (by decide)

theorem Call.fitsConn (c : Call os) {j : Nat} (hj : j+8 ≤ 2520) :
    Fits c.a.b.ram (connection c.key + w j) 8 := by
  change Fits _ (conn c.a.b c.a.q + w j) _
  rw [conn,Registered.add]
  exact c.fitsRAM (by have := c.valid.room;omega)

theorem Call.canonicalCode (c : Call os) : CanonicalCode c.a.b.base := by
  have a (r : Region) (mem : r ∈ [caller c.a.b,recordCode c.a.b,spaceCode c.a.b,tidyCode c.a.b]) :=
    (c.protectedText r mem).2.2.2.1
  refine ⟨a (caller _) (by simp),?_,?_,?_⟩
  · simpa [addr,recordCode] using a (recordCode c.a.b) (by simp) 0 (by simp [recordCode])
  · simpa [addr,spaceCode] using a (spaceCode c.a.b) (by simp) 0 (by simp [spaceCode])
  · simpa [addr,tidyCode] using a (tidyCode c.a.b) (by simp) 0 (by simp [tidyCode])

theorem Call.apartStack (c : Call os) {j : Nat} (hj : j+8 ≤ 112) :
    Apart (addr (fp c.key) j) 8 c.a.b.base 255 := by
  obtain ⟨v,_,sep,_⟩ := c.protectedText (caller c.a.b) (by simp)
  have d := separate v c.fs sep (x := c.a.b.base) (n := 255)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ (c.slot (i := j) (by omega))
  exact fun i hi k hk => (d k hk i hi).symm

theorem Call.apartRAM (c : Call os) {p : Val} (h : Fits c.a.b.ram p 8) :
    Apart p 8 c.a.b.base 255 := by
  obtain ⟨v,sep,_⟩ := c.protectedText (caller c.a.b) (by simp)
  have d := separate v c.valid.ext sep (x := c.a.b.base) (n := 255) ⟨Nat.le_refl _,Nat.le_refl _⟩ h
  exact fun i hi k hk => (d k hk i hi).symm

theorem shift (p : Val) (i j : Nat) : addr (addr p i) j = addr p (i+j) := Registered.add _ _ _

theorem disjoint (p : Val) (i j l n : Nat) (hi : i+l ≤ 120) (hj : j+n ≤ 120)
    (sep : i+l ≤ j ∨ j+n ≤ i) :
    Apart (addr p i) l (addr p j) n := by
  intro r hr s hs
  rw [shift,shift]
  intro eq
  have off : BitVec.ofNat 64 (i+r) = BitVec.ofNat 64 (j+s) := BitVec.add_right_inj p |>.mp eq
  have h := congrArg BitVec.toNat off
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem readOther (m : Mem) (p : Val) (i j : Nat) (x : Val)
    (bounds : i ≤ 112 ∧ j ≤ 112) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.writeSize .q (addr p j) x).readSize .q (addr p i) =
      m.readSize .q (addr p i) := by
  apply Mem.readN_congr
  intro r hr
  exact writeOther _ _ _ _ 8 (disjoint p i j 8 8 (by omega) (by omega) sep r hr)


theorem scratchIn {b : Buffers} {x : Val} (h : (scratch b).Contains x) : (stack b).Contains x := by
  simp only [Region.Contains,scratch,stack] at *
  omega

theorem Unchanged.code (c : Call os) (h : Unchanged c.a.b c.s.mem m) : Code c.a.b m := by
  have raw (r : Region) (mem : r ∈ [caller c.a.b,recordCode c.a.b,spaceCode c.a.b,tidyCode c.a.b])
      (i : Nat) (hi : i < r.size) : m.read (addr r.base i) = c.s.mem.read (addr r.base i) := by
    obtain ⟨valid,ram,stk,_⟩ := c.protectedText _ mem
    have here := Registered.Fits.atByte (x := r.base) (n := r.size)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ valid i hi
    exact h _ (ram _ here) (fun bad => stk _ here (scratchIn bad))
  constructor
  · intro j hj
    exact (raw (caller c.a.b) (by simp) _ hj).trans (c.code.image j hj)
  · refine Eq.trans ?_ c.code.record
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (raw (recordCode c.a.b) (by simp) j (List.mem_range.mp hj))
  · refine Eq.trans ?_ c.code.space
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (raw (spaceCode c.a.b) (by simp) j (List.mem_range.mp hj))
  · refine Eq.trans ?_ c.code.tidy
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (raw (tidyCode c.a.b) (by simp) j (List.mem_range.mp hj))

end Quic.DropSpaceRecords.X86_64
