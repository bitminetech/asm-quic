import Proofs.QuicSendVNARM64Reject
import Proofs.QuicSendVNSlot
import Proofs.QuicMessageHashARM64Data
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.Action.Registered (Completed)

abbrev readySlot (s : State) :=
  Slot (data s) (pointers s) (stackFree s) (fun _ => True)

theorem endian (m : Memory) : LittleEndian (m.read64) m.read8 :=
  Quic.MessageHash.ARM64.extractRead m

structure Ready (s : State) (m : Memory) (before : View := s.mem.read8) : Prop where
  stable : Stable s m
  slot : readySlot s
  reserved : Reserved (data s) before m.read8 (stackFree s)

theorem ready (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Completed (keyAt base s) 1 t.mem.read8 u.mem.read8)
    (fit : (keyAt base s).fits) :
    Ready s u.mem ∧ u.mem.read64 (stack s+128) = BitVec.ofNat 64 (data s).used := by
  have out : ∀ a, stackFree s a → Outside a (stack s+128) 8 := by
    intro a sep
    have := slotNat e (i:=128) (by decide)
    change (stack s+128).toNat = s.sp.toNat-144+128 at this
    have := e.room
    unfold stackFree at sep
    unfold Outside
    omega
  have prior : ∀ a, stackFree s a → t.mem.read8 a = s.mem.read8 a := by
    intro a ha
    simp only [Memory.read8,h.localMem.unchanged a ha]
  unfold keyAt at done
  obtain ⟨res,amount⟩ := reserve done fit e.geometry.queue.bound prior out
  exact ⟨⟨r.stable,e.geometry.slot fit,res⟩,readBytes (endian _) amount⟩

theorem Stable.read (h : Stable s m) (e : Entry os base s)
    (src : Slice (fun a => free s a ∧ True) a k) (fit : i+8 ≤ k) :
    m.read64 (offset a i) = s.mem.read64 (offset a i) := by
  apply read64_agrees
  intro j hj
  exact h.clearRead e (src.word i fit j hj).1

theorem Stable.actions (h : Stable s m) (e : Entry os base s) :
    m.read64 ((pointers s).scratch+8) = (data s).actions :=
  h.read e e.geometry.scratch (i:=8) (by decide)

theorem Stable.socket (h : Stable s m) (e : Entry os base s) :
    m.read64 ((pointers s).event+16) = s.mem.read64 ((pointers s).event+16) :=
  h.read e e.geometry.event (i:=16) (by decide)

theorem Stable.header (h : Stable s m) (e : Entry os base s) (hi : i+8 ≤ 32) :
    m.read64 (offset (pointers s).header i) = s.mem.read64 (offset (pointers s).header i) :=
  h.read e e.geometry.header hi

theorem Ready.outside {before : View} (h : Ready s m before) (e : Entry os base s)
    (ha : protectedAt s a) :
    Outside a (data s).slot (data s).size := by
  apply Classical.byContradiction
  intro hit
  have inside : (data s).slot.toNat ≤ a.toNat ∧ a.toNat < (data s).slot.toNat+(data s).size := by
    unfold Outside at hit;omega
  have slot := h.slot
  rcases ha with clear | saved
  · have sep := clear.2.2
    have start := slot.start
    have fit : (data s).used + (data s).size ≤ (data s).extent := slot.fit
    unfold Outside at sep;omega
  · have free := (slot.bytes.allowedAt a inside).1
    have := e.room
    unfold stackFree at free
    omega

theorem Ready.write {before : View} (h : Ready s m before) (e : Entry os base s)
    (lo : 16 ≤ i) (hi : i+8 ≤ (data s).bodyEnd) (v : Address) :
    Ready s (m.write64 (offset (data s).slot i) v) before := by
  have len := h.slot.length
  have keep (b : Address) (hb : Outside b (data s).slot (data s).size) :
      (m.write64 (offset (data s).slot i) v).cells b = m.cells b := by
    apply write64_outside
    intro j hj
    rw [show offset (data s).slot i + BitVec.ofNat 64 j = offset (data s).slot (i+j) from plus _ _ _]
    exact h.slot.apart (by omega) hb
  refine ⟨⟨store64 h.stable.keep,fun a ha => (keep a (h.outside e ha)).trans (h.stable.frame a ha)⟩,
    h.slot,h.reserved.update h.slot lo hi ?_⟩
  intro b _ hb
  have same : (m.write64 (offset (data s).slot i) v).cells b = m.cells b := by
    apply write64_outside
    intro j hj eq
    have eq' := congrArg BitVec.toNat eq
    change b.toNat = (offset (offset (data s).slot i) j).toNat at eq'
    rw [plus,h.slot.atNat (by omega)] at eq'
    unfold Outside at hb
    rw [h.slot.atNat (by omega)] at hb
    omega
  simp only [Memory.read8,same]

end Quic.SendVN.ARM64
