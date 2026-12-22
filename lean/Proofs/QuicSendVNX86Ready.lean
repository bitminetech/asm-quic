import Proofs.QuicSendVNX86Reject
import Proofs.QuicSendVNSlot
import Proofs.QuicRandomX86Hash
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

open Quic.Action.Registered (Completed)

abbrev readySlot (s : Cpu) :=
  Slot (data s) (pointers s) (stackFree s) (fun a => canonical a = true)

theorem endian (m : Mem) : LittleEndian (m.readSize .q) m.read :=
  Quic.Random.X86_64.wordLE m

structure Ready (s : Cpu) (m : Mem) (before : View := s.mem.read) : Prop where
  stable : Stable s m
  slot : readySlot s
  reserved : Reserved (data s) before m.read (stackFree s)

theorem ready (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Completed (keyAt base s) 1 t.mem.read u.mem.read)
    (fit : (keyAt base s).fits) :
    Ready s u.mem ∧ u.mem.readSize .q (spillAddress s 9) = BitVec.ofNat 64 (data s).used := by
  have out : ∀ a, stackFree s a → Outside a (spillAddress s 9) 8 := by
    intro a sep
    have := slotNat e (n:=9) (by decide)
    have := e.stackLower
    unfold stackFree outside at sep
    unfold Outside
    omega
  have prior : ∀ a, stackFree s a → t.mem.read a = s.mem.read a := by
    intro a ha
    exact h.localMem.unchanged _ ha
  unfold keyAt at done
  obtain ⟨res,amount⟩ := reserve done fit e.geometry.queue.bound prior out
  exact ⟨⟨r.stable,e.geometry.slot fit,res⟩,readBytes (endian _) amount⟩

theorem Stable.clearRead (h : Stable s m) (e : Entry os base s) (ha : free s a) :
    m.read a = s.mem.read a :=
  (h a (.inl ha)).trans ((initial e).unchanged a ha.1)

theorem Stable.read (h : Stable s m) (e : Entry os base s)
    (src : Slice (fun a => free s a ∧ canonical a = true) a k) (fit : i+8 ≤ k) :
    m.readSize .q (offset a i) = s.mem.readSize .q (offset a i) := by
  apply read_word_unchanged
  intro j hj
  exact h.clearRead e (src.word i fit j hj).1

theorem Stable.actions (h : Stable s m) (e : Entry os base s) :
    m.readSize .q ((pointers s).scratch+8) = (data s).actions :=
  h.read e e.geometry.scratch (i:=8) (by decide)

theorem Stable.socket (h : Stable s m) (e : Entry os base s) :
    m.readSize .q ((pointers s).event+16) = s.mem.readSize .q ((pointers s).event+16) :=
  h.read e e.geometry.event (i:=16) (by decide)

theorem Stable.header (h : Stable s m) (e : Entry os base s) (hi : i+8 ≤ 32) :
    m.readSize .q (offset (pointers s).header i) = s.mem.readSize .q (offset (pointers s).header i) :=
  h.read e e.geometry.header hi

theorem Ready.outside {before : View} (h : Ready s m before) (e : Entry os base s)
    (ha : free s a ∨ s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8) :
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
    have := e.stackLower
    unfold stackFree Quic.TlsHash.X86_64.outside at free
    omega

theorem Ready.write {before : View} (h : Ready s m before) (e : Entry os base s)
    (lo : 16 ≤ i) (hi : i+8 ≤ (data s).bodyEnd) (v : Val) :
    Ready s (m.writeSize .q (offset (data s).slot i) v) before := by
  have len := h.slot.length
  have keep (b : Val) (hb : Outside b (data s).slot (data s).size) :
      (m.writeSize .q (offset (data s).slot i) v).read b = m.read b := by
    apply writeN_outside
    intro j hj
    change j < 8 at hj
    rw [show offset (data s).slot i + BitVec.ofNat 64 j = offset (data s).slot (i+j) from plus _ _ _]
    exact h.slot.apart (by omega) hb
  refine ⟨fun a ha => (keep a (h.outside e ha)).trans (h.stable _ ha),
    h.slot,h.reserved.update h.slot lo hi ?_⟩
  intro b _ hb
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have eq' := congrArg BitVec.toNat eq
  change b.toNat = (offset (offset (data s).slot i) j).toNat at eq'
  rw [plus,h.slot.atNat (by omega)] at eq'
  unfold Outside at hb
  rw [h.slot.atNat (by omega)] at hb
  omega

end Quic.SendVN.X86_64
