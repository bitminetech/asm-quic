import Proofs.QuicStreamFreeX86Transfer
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {rx : Bool} {off : Nat}

theorem nested_slot (e : Loaded load a) :
    Cell os.profile (buffers a) ((buffers a).sp - 128) := by
  have eq : (buffers a).sp - 128 = (buffers a).stackBase os.profile + BitVec.ofNat 64 0 := by
    unfold Buffers.stackBase
    rw [(sizes os (buffers a)).stack,BitVec.add_zero]
    rfl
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
    have eq : p.sp - 128 = p.stackBase os.profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [(sizes os p).stack,BitVec.add_zero]
      rfl
    rw [eq]
    exact free_cell e (by decide) (by decide) c.spill _
  · rw [read_word _ _ cell.fit,mem,wordWritten]
  · rw [mem]
    have lo : (p.sp - 128).toNat + 8 ≤ (releaseCell p).toNat := by
      have bound : 128 ≤ p.sp.toNat := by
        have := e.geometry.stackNonWrapping
        rw [(sizes os p).stack] at this
        exact this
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
    view,spill,c.ambient,c.state,c.stream,c.conn⟩

end Quic.StreamFree.X86_64
