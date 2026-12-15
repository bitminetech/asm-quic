import Proofs.QuicStreamAdvanceRISCV64Bytes

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered
open Quic.StreamDrop (read_write_eq readLE_agree head_bounds)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


def allowed (p : Buffers) (v : Address) : Prop :=
  p.stateRegion.Contains v ∨ (p.stackWrite .linuxRV).Contains v

def MemoryFrame (allow : Address → Prop) (before final : Bytes) :=
  ∀ v, ¬ allow v → final v.toNat = before v.toNat

theorem MemoryFrame.trans {allow : Address → Prop} {m n t : Bytes} (h : MemoryFrame allow m n)
    (k : MemoryFrame allow n t) : MemoryFrame allow m t :=
  fun v out => (k v out).trans (h v out)

theorem MemoryFrame.weaken {allow more : Address → Prop} {m n : Bytes} (h : MemoryFrame allow m n)
    (le : ∀ v, allow v → more v) : MemoryFrame more m n :=
  fun v out => h v fun hit => out (le v hit)

theorem MemoryFrame.store (m : Bytes) {r : Region} (v w : Address) (fit : inside r v 8) :
    MemoryFrame r.Contains m (written m v w) := by
  intro x outside
  rcases fit with ⟨lo,hi⟩
  unfold written Write.apply
  dsimp only
  rw [if_neg (by unfold Region.Contains at outside; omega)]

theorem MemoryFrame.state {m n : Bytes} (h : MemoryFrame (p.stackWrite .linuxRV).Contains m n)
    (geo : Geometry .linuxRV p) : ∀ i < p.extent, stateBytes n p i = stateBytes m p i := by
  intro i lt
  have fit : i+1 ≤ p.extent := lt
  have eq : (ptr p i).toNat = p.state.toNat + i := offset_nat geo.stateValid fit (by decide : 0 < 1)
  have mem : p.stateRegion.Contains (ptr p i) := by
    change p.state.toNat ≤ (ptr p i).toNat ∧ (ptr p i).toNat < p.state.toNat+p.extent
    omega
  unfold stateBytes
  rw [← eq]
  exact h _ (geo.stateApart (p.stackRead .linuxRV) (by simp) _ mem)

theorem MemoryFrame.stack {m n : Bytes} (h : MemoryFrame p.stateRegion.Contains m n)
    (geo : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ 48) :
    wordAt n (slot p d) = wordAt m (slot p d) := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  have inside := offset_in geo.stackValid (stackFit geo fit).1 hj
  have endFit := (stackFit geo fit).2.2
  have nat : (slot p d+BitVec.ofNat 64 j).toNat = (slot p d).toNat+j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [← nat]
  exact h _ fun state => geo.stateApart (p.stackRead .linuxRV) (by simp) _ state inside

theorem slotKeep (geo : Geometry .linuxRV p) (m : Bytes) (d j : Nat)
    (fit : d+8 ≤ 48) (other : j+8 ≤ 48) (apart : d+8 ≤ j ∨ j+8 ≤ d) (w : Address) :
    wordAt (written m (slot p d) w) (slot p j) = wordAt m (slot p j) := by
  apply wordPreserved
  rw [(stackFit geo fit).2.1,(stackFit geo other).2.1]
  omega

def streamOf (a : Invocation) := offsetWord (bytes a a.initial) (buffers a)

theorem streamHeadFits (a : Invocation) : StreamAdvance.headField (streamOf a) + 8 ≤ a.extent := by
  have st := (StreamDrop.head_bounds a.input.queue.slot).2.1
  have fit := a.input.heap.containsHeap.2
  exact Nat.le_trans st (Nat.le_trans (Nat.le_add_right _ _) fit)

theorem headScope (a : Invocation) (geo : Geometry .linuxRV (buffers a)) :
    canRead (buffers a) (headAddress (buffers a) (streamOf a)) 8 ∧
    canWrite (buffers a) (headAddress (buffers a) (streamOf a)) 8 :=
  stateScope geo (streamHeadFits a) (head_bounds a.input.queue.slot).2.2

structure Saved (a : Invocation) (m : Bytes) : Prop where
  state : wordAt m (slot (buffers a) 0) = (buffers a).state
  stream : wordAt m (slot (buffers a) 8) = ptr (buffers a) (streamOf a)
  link : wordAt m (slot (buffers a) 40) = (buffers a).ret

theorem Saved.stateWrite {m n : Bytes} (saved : Saved a m) (geo : Geometry .linuxRV (buffers a))
    (h : MemoryFrame (buffers a).stateRegion.Contains m n) : Saved a n :=
  ⟨(h.stack geo (d := 0) (by decide)).trans saved.state,
    (h.stack geo (d := 8) (by decide)).trans saved.stream,
    (h.stack geo (d := 40) (by decide)).trans saved.link⟩

theorem Saved.loan (saved : Saved a m) (geo : Geometry .linuxRV (buffers a)) (w : Address) :
    Saved a (written m (slot (buffers a) 16) w) :=
  ⟨(slotKeep geo m 16 0 (by decide) (by decide) (by decide) _).trans saved.state,
    (slotKeep geo m 16 8 (by decide) (by decide) (by decide) _).trans saved.stream,
    (slotKeep geo m 16 40 (by decide) (by decide) (by decide) _).trans saved.link⟩

structure Control (a : Invocation) (s : RAMMachine) : Prop where
  call : CallFrame a s
  sp : HasWord s 2 (frame (buffers a))
  memory : MemoryFrame (allowed (buffers a)) (bytes a a.initial) (bytes a s)
  saved : Saved a (bytes a s)

theorem buffer_return (e : Loaded l a) : (buffers a).ret = continuation l := by
  change reg a.initial .x1 = _
  rw [reg,e.returning]; rfl

theorem buffer_entry (e : Loaded l a) : (buffers a).entry = l.actualEntry := by
  change a.caller.actualEntry = _
  rw [e.caller]

theorem actual_release (e : Loaded l a) :
    a.callee.actualCall = l.actualEntry + 126 ∧
    a.callee.actualEntry = l.actualEntry + 126 - 40686 ∧
    returnPC a.callee = l.actualEntry + 130 := by
  have ent := e.incoming.1
  obtain ⟨target, site, slide⟩ := e.link
  unfold returnPC
  rw [a.callee.entryIdentity,a.callee.callIdentity,l.entryIdentity,target,site,slide,ent]
  simp only [linkMap,Quic.Put24.Contract.Profile.callLength]
  bv_omega

theorem callTarget (e : Loaded l a) :
    address l.actualEntry 126 + sign_extend (m := 64) (-40686 : BitVec 21) = a.callee.actualEntry := by
  rw [(actual_release e).2.1,show sign_extend (m := 64) (-40686 : BitVec 21) =
    (-40686 : Address) by decide +kernel,← BitVec.sub_eq_add_neg]; rfl

theorem mapReg (s : RAMMachine) (q : Register) [Inhabited (RegisterType q)]
    (present : (s.regs.get? q).isSome) : s.regs.get? q = some (reg s q) := by
  unfold reg
  cases h : s.regs.get? q <;> simp_all

theorem width_bound (pc : Address) (i : Nat) :
    0 < fetchWidth pc i ∧ fetchWidth pc i ≤ 4 := by
  unfold fetchWidth
  split <;> decide

def event (p : Buffers) (i : Nat) (data : List (Quic.HeapFree.Registered.Access × Address × Nat) := []) : Event :=
  ⟨address p.entry i,fetchWidth (address p.entry i) i,data⟩

end Quic.StreamAdvance.RISCV64
