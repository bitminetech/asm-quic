import Proofs.QuicHistoryReserveImages
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Invariant

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

variable {data : Bytes} {n : Nat}

theorem frameIs (os : OS) (b : Buffers) : b.frame os.profile = frame b := by cases os <;> rfl

theorem byteAt (m : Memory) (v : Address) :
    bytes m v.toNat = UInt8.ofBitVec (m.read8 v) := by
  simp only [bytes,HeapAlloc.ARM64.bytes,if_pos v.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem View.codeBytes (v : View c data n s) :
    Holds s.mem.read8 (c.d.b.code os.profile) (text os.profile) :=
  v.frame.text c.data (byteAt _) (byteAt _)

theorem View.outside (h : View c data n s) (v : Address)
    (ram : ¬ c.d.b.ram.Contains v) (stack : ¬ (frame c.d.b).Contains v) :
    s.mem.read8 v = c.s.mem.read8 v := by
  rw [← frameIs os] at stack
  have eq := h.frame v.toNat ram stack
  rw [byteAt,byteAt] at eq
  exact congrArg UInt8.toBitVec eq

theorem View.saved (h : View c data n s) {j : Nat} (small : j < n) :
    s.mem.read64 (savedAt c.d j) = savedValue c.s j := by
  rw [read8View _ _ (savedFits c.d (Nat.lt_of_lt_of_le small h.bound)),h.stack _ small]
  simp

theorem View.loadSlots (h : View c data n s) :
    s.mem.read64 (Offset c.d.b.request 8) = BitVec.ofNat 64 c.d.a.requestSlots := by
  have valid : c.d.b.request.toNat+16 ≤ 2^64 := c.d.valid.request
  have e : (Offset c.d.b.request 8).toNat = c.d.b.request.toNat+8 :=
    HeapAlloc.Registered.offset_nat c.d.valid.request (d := 8) (w := 8) (Nat.le_refl _) (by decide)
  rw [read8View _ _ (by rw [e];omega),entrySlots c.data h.frame]

theorem View.loadConn (h : View c data n s) :
    s.mem.read64 c.d.b.request = BitVec.ofNat 64 c.d.a.connection.start := by
  have valid : c.d.b.request.toNat+16 ≤ 2^64 := c.d.valid.request
  rw [read8View _ _ (by omega),entryConn c.data h.frame]

open Quic.StreamDropRx.ARM64 (MemoryFrame)

def mutableByte (b : Buffers) (x : Address) := b.ram.Contains x ∨ (frame b).Contains x

theorem Frame.memory (h : Frame c s) : MemoryFrame (mutableByte c.d.b) c.s.mem s.mem :=
  ⟨fun x out => h.1 x (fun z => out (.inl z)) (fun z => out (.inr z)),h.2.1,h.2.2⟩

theorem Frame.extend {allowed : Address → Prop} (h : Frame c s)
    (pres : MemoryFrame allowed s.mem t.mem)
    (sub : ∀ v, allowed v → mutableByte c.d.b v) : Frame c t :=
  ⟨fun x ram stack => (pres.outside x (fun hit => (sub x hit).elim ram stack)).trans
    (h.1 x ram stack), fun x => (pres.perm x).trans (h.2.1 x),
    fun x w read => pres.readable x w (h.2.2 x w read)⟩

theorem textApart (c : Call os) {r : Region} (mem : r ∈ c.d.b.images os.profile) {i : Nat}
    (hi : i < r.size) : ¬ mutableByte c.d.b (Offset r.base i) := by
  have v := c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)
  have inside := HeapAlloc.Registered.offset_in v.1 (a := r.base) (w := r.size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  have apart := v.2.2.2.1
  rw [stackFrame] at apart
  exact fun bad => bad.elim (fun a => v.2.1 _ a inside) (fun b => apart _ b inside)

theorem Frame.permits (h : Frame c s) : Permission c.d.b s.mem := by
  have fr := h.memory
  have grant := c.grants
  refine ⟨?_,keepAllocator fr grant.allocator ?_,fr.callee grant.release ?_,
    fun v w f => fr.readable _ _ (grant.ramRead v w f),
    fun v w f => (fr.writeable _ _).trans (grant.ramWrite v w f),
    fun v w f => fr.readable _ _ (grant.input v w f),
    fun v w f => fr.readable _ _ (grant.stackRead v w f),
    fun v w f => (fr.writeable _ _).trans (grant.stackWrite v w f)⟩
  · intro i
    obtain ⟨align,exec,got⟩ := grant.caller i
    refine ⟨align,(fr.executable _ _).trans exec,?_⟩
    rw [← got,fr.read32]
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply textApart (r := c.d.b.code os.profile) c List.mem_cons_self
    have bound : i.val < 103 := i.isLt
    rw [codeSize];omega
  · intro i hi
    exact textApart (r := c.d.b.allocText os.profile) c (List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [allocLength];exact hi)
  · intro i hi
    exact textApart (r := c.d.b.freeText os.profile) c
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (by rw [freeLength];exact hi)


end Quic.HistoryReserve.ARM64
