import Proofs.QuicDropSpaceRecordsARM64Permissions
import Proofs.QuicRingTidyARM64Bytes

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.ARM64 (write64_readOutside word_roundtrip)
variable {os : OS} {c : Call os} {d : Bytes} {m : Memory} {n : Nat}

def stackWord (b : Buffers) (j : Nat) := fp b + w (8*j)
def savedReg (j : Nat) : BitVec 5 := BitVec.ofNat 5 (if j < 2 then j+29 else j+17)

/-- Retain the concrete memory operations for a caller resuming after retirement.
    Each operation is a word store, so permissions and readability can be transported. -/
inductive Stores (start : Memory) : Memory → Prop where
  | initial : Stores start start
  | word {m : Memory} (prior : Stores start m) (x v : Word) : Stores start (m.write64 x v)

structure Context (c : Call os) (d : Bytes) (n : Nat) (m : Memory) : Prop where
  permits : Permits c.a.b m
  stores : Stores c.s.mem m
  frame : Unchanged c.a.b c.s.mem m
  state : Mirrors m.read8 c.a.b.ram d
  input : Mirrors m.read8 c.a.b.input c.a.raw
  saved : ∀ j < n, m.read64 (stackWord c.a.b j) = reg c.s (savedReg j)

theorem Context.init (c : Call os) : Context c c.a.data 0 c.s.mem :=
  ⟨c.perms,.initial,fun _ _ _ => rfl,c.data,c.request,fun j h => by omega⟩

theorem Call.ws (c : Call os) {j : Nat} (h : j < 14) : Fits (stack c.a.b) (stackWord c.a.b j) 8 :=
  c.stackFits (by omega)

theorem stackApart (b : Buffers) {i j : Nat} (lo : i < j) (hi : j < 14) :
    Apart (stackWord b i) 8 (stackWord b j) 8 := by
  intro a ha d hd eq
  simp only [stackWord,w,BitVec.add_assoc] at eq
  have h := congrArg (fun z => z - fp b) eq
  simp only [BitVec.add_comm (fp b),BitVec.add_sub_cancel] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at this
  omega

theorem Context.push (h : Context c d n m) (j : Nat) (hj : j < 14) (le : n ≤ j) (v : Word) :
    Context c d n (m.write64 (stackWord c.a.b j) v) := by
  have fit := c.ws hj
  refine ⟨h.permits.write c (.inr fit) v,h.stores.word _ _,h.frame.write c (.inr fit) v,?_,?_,?_⟩
  · rw [RingTidy.ARM64.writeWord]
    exact h.state.other c.valid.ext v (fun i hi hi' => c.noAlias _ hi' (fit.atByte c.fs i hi))
  · rw [RingTidy.ARM64.writeWord]
    exact h.input.other c.fi v (fun i hi hi' => c.reqSeparate _ hi' (fit.atByte c.fs i hi))
  · intro i hi
    rw [write64_readOutside _ _ _ _ (stackApart _ (by omega : i < j) hj),h.saved i hi]

theorem Context.save (h : Context c d n m) (hn : n < 12) :
    Context c d (n+1) (m.write64 (stackWord c.a.b n) (reg c.s (savedReg n))) := by
  have prior := h.push n (by omega) (Nat.le_refl _) (reg c.s (savedReg n))
  refine ⟨prior.permits,prior.stores,prior.frame,prior.state,prior.input,?_⟩
  intro j hj
  by_cases same : j = n
  · subst j;exact word_roundtrip _ _ _
  · exact prior.saved j (by omega)

theorem Context.load (h : Context c d n m) {i : Nat} (hi : i+8 ≤ c.a.b.extent) :
    m.read64 (offset c.a.b.state i) = w (readWord d i) := h.state.read c.valid.ext hi

theorem Context.store (h : Context c d n m) (hn : n ≤ 12) {i : Nat} (hi : i+8 ≤ c.a.b.extent)
    {x : Nat} (hx : x < 2^64) :
    Context c (writeWord d i x) n (m.write64 (offset c.a.b.state i) (w x)) := by
  have fit := c.fitsRAM hi
  refine ⟨h.permits.write c (.inl fit) _,h.stores.word _ _,h.frame.write c (.inl fit) _,?_,?_,?_⟩
  · rw [RingTidy.ARM64.writeWord]
    exact h.state.store c.valid.ext hi x hx
  · rw [RingTidy.ARM64.writeWord]
    have dis := c.valid.layout.requestSeparate
    rw [c.valid.state,c.valid.input] at dis
    exact h.input.other c.fi _ (fun j hj hj' => dis _ (fit.atByte c.valid.ext j hj) hj')
  · intro j hj
    have dis := separate c.valid.ext c.fs c.noAlias fit (c.ws (j := j) (by omega))
    exact (write64_readOutside _ _ _ _ (fun i a k b => Ne.symm (dis k b i a))).trans (h.saved j hj)

theorem Context.header (h : Context c d n m) {i : Nat} (hi : i+8 ≤ 2520) :
    m.read64 (conn c.a.b c.a.q + w i) = w (readWord d (c.a.q.connection+i)) := by
  rw [conn,Registered.add]
  exact h.load (by have := c.valid.room;omega)

end Quic.DropSpaceRecords.ARM64
