import Proofs.QuicConnFreeX86Execute
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {rx : Site} {off : Nat}

theorem nested_slot (e : Loaded load a) :
    Cell os.profile (buffers a) ((buffers a).sp - 128) := by
  have eq : (buffers a).sp - 128 = (buffers a).stackBase os.profile + BitVec.ofNat 64 128 := by
    unfold Buffers.stackBase
    rw [(sizes os (buffers a)).stack]
    bv_omega
  rw [eq]
  exact frame_cell e (by decide) (by decide)

theorem nested_return (e : Loaded load a) (c : Control a m s) (link : Address)
    (store : t.mem = s.mem.writeSize .q (s.regs.rsp - 8) link) :
    Framed a t ∧ View (buffers a) (bytes t.mem) m ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    t.mem.readSize .q (s.regs.rsp - 8) = link ∧
    readLE (bytes t.mem) (releaseCell (buffers a)).toNat 8 =
      readLE (bytes s.mem) (releaseCell (buffers a)).toNat 8 := by
  let p := buffers a
  have stack : s.regs.rsp - 8 = p.sp - 128 := by
    rw [c.sp]; unfold frameBase; unfold p; bv_omega
  rw [stack] at store ⊢
  have cell := nested_slot e
  obtain ⟨frame,mem⟩ := store_at e c.frame (Or.inr cell.write) store
  refine ⟨frame,?_,?_,?_,?_⟩
  · rw [mem]; exact c.view.stack e.geometry cell.read _
  · rw [mem]
    have eq : p.sp - 128 = p.stackBase os.profile + BitVec.ofNat 64 128 := by
      unfold Buffers.stackBase
      rw [(sizes os p).stack]
      bv_omega
    rw [eq]
    exact free_cell e (by decide) (by decide) c.spill _
  · rw [read_word _ _ cell.fit,mem,wordWritten]
  · rw [mem]
    have lo : (p.sp - 128).toNat + 8 ≤ (releaseCell p).toNat := by
      have bound : 128 ≤ p.sp.toNat := by
        have := e.geometry.stackNonWrapping
        rw [(sizes os p).stack] at this
        exact Nat.le_trans (by decide : 128 ≤ 256) this
      unfold releaseCell frameBase
      bv_omega
    apply Quic.StreamDropRx.readLE_agree
    intro i hi
    unfold written Write.apply
    dsimp only
    rw [if_neg (fun hit => Nat.not_lt_of_ge (Nat.le_trans lo (Nat.le_add_right _ _)) hit.2)]

theorem park (e : Loaded load a) (c : Control a m s)
    (arg0 : s.regs.rdi = (buffers a).state) (arg1 : s.regs.rsi = releaseCell (buffers a))
    (offset : readLE (bytes s.mem) (releaseCell (buffers a)).toNat 8 = off)
    (ret : s.rip + 5 = (heapArgs (buffers a) rx).continuation)
    (dest : Address) (target : dest = (buffers a).heapEntry) :
    Parked a {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5), rip := dest} rx off m := by
  let t : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5), rip := dest}
  obtain ⟨f,view,spill,link,keep⟩ := nested_return e c (t := t) (s.rip + 5) rfl
  have sp : s.regs.rsp - 8 = (heapArgs (buffers a) rx).stack := by
    rw [c.sp]
    change (buffers a).sp - 120 - 8 = (buffers a).sp - 128
    bv_omega
  have dir : s.flags.df = false := (congrArg Prod.fst c.ambient).trans e.directionClear
  exact ⟨⟨f,keep.trans offset,target,c.live,arg0,arg1,sp,link.trans ret,dir⟩,
    view,spill,c.ambient,c.state,c.conn⟩

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem tls_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 43 + 5 + (-39456) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .tls) (-39408) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .tls] at h
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem history_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 96 + 5 + (-39509) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .history) (-39408) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .history] at h
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem ring_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 117 + 5 + (-39530) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .ring) (-39408) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .ring] at h
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem token_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 142 + 5 + (-39555) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .token) (-39408) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .token] at h
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem tx_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 180 + 5 + (-39593) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .tx) (-39408) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .tx] at h
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem rx_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 205 + 5 + (-39618) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .rx) (-39408) (by cases os <;> decide +kernel)
  rw [e.link.heap_target .rx] at h
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem slot_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 279 + 5 + (-38252) = (buffers a).slotEntry := by
  have h := call_target e e.link.slot (-37968) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem stream_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 305 + 5 + (7162) = (buffers a).streamEntry := by
  have h := call_target e e.link.stream (7472) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

variable {d n : Nat}

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes t.mem = written (bytes s.mem) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes t.mem) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  have result : Updated (buffers a) (bytes s.mem) (bytes t.mem) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry (spill_scope e i hi))⟩

end Quic.ConnFree.X86_64
