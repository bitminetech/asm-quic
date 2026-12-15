import Proofs.QuicHistoryReserveImages
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Invariant

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

variable {data : Bytes} {n : Nat}

theorem frameIs (os : OS) (b : Buffers) : b.frame os.profile = frame b := by cases os <;> rfl

theorem byteAt (m : Mem) (v : Address) :
    bytes m v.toNat = UInt8.ofBitVec (m.read v) := by
  simp only [bytes,HeapAlloc.X86_64.bytes,if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem View.codeBytes (v : View c data n s) :
    Holds s.mem.read (c.d.b.code os.profile) (text os.profile) :=
  v.frame.text c.data (byteAt _) (byteAt _)

theorem View.outside (h : View c data n s) (v : Address)
    (ram : ¬ c.d.b.ram.Contains v) (stack : ¬ (frame c.d.b).Contains v) :
    s.mem.read v = c.s.mem.read v := by
  rw [← frameIs os] at stack
  have eq := h.frame v.toNat ram stack
  rw [byteAt,byteAt] at eq
  exact congrArg UInt8.toBitVec eq

theorem View.saved (h : View c data n s) {j : Nat} (small : j < n) :
    s.mem.readSize .q (savedAt c.d j) = savedValue c.s j := by
  rw [read8View _ _ (savedFits c.d (Nat.lt_of_lt_of_le small h.bound)),h.stack _ small]
  simp

theorem View.loadSlots (h : View c data n s) :
    s.mem.readSize .q (Offset c.d.b.request 8) = BitVec.ofNat 64 c.d.a.requestSlots := by
  have valid : c.d.b.request.toNat+16 ≤ 2^64 := c.d.valid.request
  have e : (Offset c.d.b.request 8).toNat = c.d.b.request.toNat+8 :=
    HeapAlloc.Registered.offset_nat c.d.valid.request (d := 8) (w := 8) (Nat.le_refl _) (by decide)
  rw [read8View _ _ (by rw [e];omega),entrySlots c.data h.frame]

theorem View.loadConn (h : View c data n s) :
    s.mem.readSize .q c.d.b.request = BitVec.ofNat 64 c.d.a.connection.start := by
  have valid : c.d.b.request.toNat+16 ≤ 2^64 := c.d.valid.request
  rw [read8View _ _ (by omega),entryConn c.data h.frame]

theorem View.atText (h : View c data n s) {r : Region}
    (mem : r ∈ c.d.b.images os.profile) {i : Nat} (hi : i < r.size) :
    s.mem.read (addr r.base i) = c.s.mem.read (addr r.base i) := by
  have valid := (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
  have eq := h.frame.image mem (contains valid hi)
  rw [byteAt,byteAt] at eq
  exact congrArg UInt8.toBitVec eq

theorem View.images (h : View c data n s) : Code c.d.b s.mem := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · have mem : c.d.b.code os.profile ∈ c.d.b.images os.profile := List.mem_cons_self
    exact (h.atText mem (i := i) (by rw [codeSize];exact hi)).trans (c.code.caller i hi)
  · have mem : c.d.b.allocText os.profile ∈ c.d.b.images os.profile :=
      List.mem_cons_of_mem _ List.mem_cons_self
    exact (h.atText mem (i := i) (by rw [allocSize];exact hi)).trans (c.code.allocator i hi)
  · have mem : c.d.b.freeText os.profile ∈ c.d.b.images os.profile :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (h.atText mem (i := i) (by rw [freeSize];exact hi)).trans (c.code.release i hi)

theorem View.link (h : View c data n s) : s.mem.readSize .q c.d.b.sp = c.d.b.ret := by
  refine Eq.trans ?_ c.link
  apply Mem.readN_congr
  intro j hj
  change j < 8 at hj
  have b : (stack c.d.b).base.toNat = c.d.b.sp.toNat-128 := by
    rw [← stackFrame os,stackNat,show frameSize os.profile = 128 by cases os <;> rfl]
  have top := c.d.valid.frame
  have low := c.d.valid.stack
  rw [stackFrame] at top
  rw [show frameSize os.profile = 128 by cases os <;> rfl] at low
  change (stack c.d.b).base.toNat + 136 ≤ 2^64 at top
  have endEq : c.d.b.sp.toNat + 8 ≤ 2^64 := by omega
  have nat : (addr c.d.b.sp j).toNat = c.d.b.sp.toNat+j := by
    simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega : c.d.b.sp.toNat + j < 2^64)]
  have inside : (stack c.d.b).Contains (addr c.d.b.sp j) := by
    unfold Region.Contains;rw [b,nat];change _ ∧ _ < _+136;omega
  have sep := c.d.valid.separated.2.1
  rw [stackFrame] at sep
  apply h.outside _ (fun z => sep _ z inside)
  change ¬ ((stack c.d.b).base.toNat ≤ (addr c.d.b.sp j).toNat ∧
    (addr c.d.b.sp j).toNat < (stack c.d.b).base.toNat + 128)
  omega


end Quic.HistoryReserve.X86_64
